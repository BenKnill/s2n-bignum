(* Input fields are path, line, binding, and the unchanged HOL quotation.
   A missing quotation is an explicitly computed binding. Output classifications
   come from this HOL session. Each successful proof has no hypotheses. *)
needs "x86/proofs/c_call_equiv.ml";;

let x86_call_collect_corpus lengths dir =
  let proved = ref [] in
  let sources = open_out (Filename.concat dir "loaded-md5.tsv") in
  List.iter (fun (name,digest) -> Printf.fprintf sources "%s\t%s\n" name (Digest.to_hex digest))
    !Hol_loader.loaded_files;
  close_out sources;
  if not(can get_type_arity "ring") then loadt (Filename.concat dir "ring_type.ml");
  let previous = Hashtbl.create 2048 in
  let quote text =
    if String.starts_with ~prefix:"ADD_IBT_RULE " text then
      let sub = String.sub text 13 (String.length text - 13) in
      let source = Hashtbl.find previous sub in
      (* Use the very constructor ADD_IBT_RULE submits to prove. *)
      let trimmed = rand(find_term (x86_call_head "bytes_loaded") source) in
      let definition = find ((=) trimmed o lhs o concl) (definitions()) in
      let full = rand(rhs(concl definition)) in
      x86_ibt_statement trimmed full source
    else parse_term text in
  let load_code eta windows =
    let base = "mldsa_rej_uniform_eta"^eta in
    let id = base^(if windows then "_windows" else "") in
    if not(can get_const_type (id^"_tmc")) then
      let path = "x86/mldsa/"^base^"_VARIABLE_TIME."^(if windows then "obj" else "o") in
      ignore(define_trimmed (id^"_tmc") (define_from_elf (id^"_mc") path)) in
  do_list (fun e -> load_code e false; load_code e true) ["2";"4"];
  let table = open_out (Filename.concat dir "coverage.tsv") in
  let forms = open_out (Filename.concat dir "proved-forms.tsv") in
  output_string forms "binding\tclaim\tfree parameters\tHOL conclusion\n";
  let demos = open_out (Filename.concat dir "x25519.txt") in
  let mutations = open_out (Filename.concat dir "mutations.tsv") in
  let readfile n = open_in (Filename.concat dir n) in
  let clean s = String.map (function '\t'|'\r'|'\n' -> ' ' | c -> c) s in
  let emit path loc name status reason =
    Printf.fprintf table "%s\t%s\t%s\t%s\t%s\n%!" path loc name status (clean reason) in
  output_string table "source\tline\tbinding\tclassification\tevidence\n";
  let display t = string_of_term t in
  let status reason f = try f () with Failure s -> failwith(reason^": "^s) in
  let each fields = match fields with
    | [path;loc;name;quoted] ->
      (try
         if quoted = "" then failwith "computed ADD_IBT_RULE binding; no literal statement" else
         let orig = status "HOL parse or computed statement" (fun () -> quote quoted) in
         Hashtbl.add previous name orig;
         let safe = Filename.check_suffix name "_SAFE" in
         let facts,form = status "translate" (fun () -> x86_c_call_form ~lengths safe orig) in
         let g = itlist (curry mk_imp) facts (mk_eq(orig,form)) in
         let th,goal,classif,detail = try
           prove(g,X86_C_CALL_EQUIV_TAC),g,"exact","statement schema"
           with Failure why ->
             if not safe || not(is_exists orig) then failwith ("equivalence: "^why) else
             let imp = mk_imp(orig,form) in
             let goal = itlist (curry mk_imp) facts imp in
             try prove(goal,REPLICATE_TAC (length facts) DISCH_TAC THEN X86_C_CALL_COROLLARY_TAC),
                 goal,"corollary","source trace bounds imply the C_CALL bounds; converse unproved"
             with Failure _ -> failwith ("equivalence: "^why) in
         if hyp th <> [] || not(aconv (concl th) goal) then failwith "unexpected conclusion";
         let discharged = rev_itlist
           (fun f th -> MP th (prove(f,REWRITE_TAC lengths))) facts th in
         let final = if classif="exact" then mk_eq(orig,form) else mk_imp(orig,form) in
         if hyp discharged <> [] || not(aconv (concl discharged) final)
         then failwith "undischarged length premise";
         if path = "x86/proofs/curve25519_x25519.ml" then
           Printf.fprintf demos "%s\n%s\n\n%!" name (display form);
         let typed t = fst(dest_var t)^":"^string_of_type(type_of t) in
         Printf.fprintf forms "%s\t%s\t%s\t%s\n%!" name classif
           (clean(String.concat "; " (map typed (frees(concl discharged))))) (clean(display(concl discharged)));
         let detail = if safe && not(is_exists orig) then
           detail^"; memory-only SAFE trace retained in state predicates" else detail in
         let detail = if facts = [] then detail else detail^"; discharged "^String.concat ", " (map display facts) in
         emit path loc name classif detail;
         proved := ("X86_C_CALL_SCHEMA_" ^ name, discharged) :: !proved
       with Failure reason -> emit path loc name "not covered" reason
          | Not_found -> emit path loc name "not covered" "computed statement dependency unavailable")
    | _ -> failwith "invalid corpus record" in
  let rec consume ch f =
    match (try Some(input_line ch) with End_of_file -> None) with
    | None -> close_in ch
    | Some l -> f(String.split_on_char '\t' l); consume ch f in
  consume (readfile "statements.tsv") each;
  let negatives = ref 0 in
  consume (readfile "negative-inputs.tsv")
    (function [tag;source;altered] ->
       let orig = parse_term source and bad = parse_term altered in
       let facts,form = x86_c_call_form false orig in
       if facts <> [] || aconv orig bad then failwith ("invalid mutation: "^tag);
       ignore(prove(mk_eq(orig,form),X86_C_CALL_EQUIV_TAC));
       let result = try ignore(prove(mk_eq(bad,form),X86_C_CALL_EQUIV_TAC)); None
                    with Failure msg -> Some msg in
       (match result with
        | None -> failwith ("mutation unexpectedly proved: "^tag)
        | Some why -> incr negatives; Printf.fprintf mutations "%s\trejected\t%s\n%!" tag (clean why))
     | _ -> failwith "invalid mutation record");
  close_out table; close_out forms; close_out demos; close_out mutations;
  if !negatives < 10 then failwith "missing mutations";
  check_axioms();
  print_endline "BEGIN HOL AXIOMS";
  List.iter (fun th -> print_endline (string_of_thm th)) (axioms());
  print_endline "END HOL AXIOMS";
  List.rev !proved;;

let x86_call_check_corpus lengths dir =
  ignore (x86_call_collect_corpus lengths dir);
  print_endline "X86 C_CALL CORPUS COMPLETE";;
