(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Corpus check: every arm SUBROUTINE_CORRECT / SUBROUTINE_SAFE statement is *)
(* parsed in the base context (function-specific constants become free      *)
(* variables), translated, and ORIG <=> C_CALL (or ==>) is proved by        *)
(* CCALL_EQUIV_ARM.  Run after arm/proofs/base.ml.                           *)
(* ========================================================================= *)

needs "arm/proofs/c_call_at.ml";;

let ccall_read_file f =
  let ic = open_in_bin f in
  let n = in_channel_length ic in
  let s = really_input_string ic n in close_in ic; s;;

(* (name, Some statement text) for each "let NAME_SUBROUTINE_{CORRECT,SAFE} =" *)
(* at the start of a line; None if no backquoted term follows before the   *)
(* next "let" (a computed statement).                                       *)
let ccall_statements_of_file f =
  let s = ccall_read_file f in
  let n = String.length s in
  let is_id c = (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' ||
                (c >= 'a' && c <= 'z') in
  let ends_with x suf = let lx = String.length x and ls = String.length suf in
                        lx >= ls && String.sub x (lx-ls) ls = suf in
  let find_from i sub =
    let m = String.length sub in
    let rec go j = if j + m > n then n
                   else if String.sub s j m = sub then j else go (j+1) in
    go i in
  let rec scan i acc =
    let j = find_from i "\nlet " in
    if j >= n then List.rev acc else
    let k0 = j + 5 in
    let k = ref k0 in
    while !k < n && is_id s.[!k] do incr k done;
    let name = String.sub s k0 (!k - k0) in
    if not(ends_with name "_SUBROUTINE_CORRECT" || ends_with name "_SUBROUTINE_SAFE")
    then scan (j+1) acc else
    let nextlet = find_from (j+1) "\nlet " in
    let b1 = try String.index_from s !k '`' with Not_found -> n in
    if b1 > nextlet then scan (j+1) ((name,None)::acc) else
    let b2 = String.index_from s (b1+1) '`' in
    scan (b2+1) ((name,Some(String.sub s (b1+1) (b2-b1-1)))::acc) in
  scan 0 [];;

(* ------------------------------------------------------------------------- *)
(* Code constants.  A statement whose code length appears as a literal gets  *)
(* the premise |- LENGTH mc = L from ccall_length_hyps.  To discharge it,    *)
(* the upstream definition "let mc = define_assert_from_elf ... ;;" is      *)
(* copied verbatim from the proof file into defs_dir/<mc>.ml and loaded     *)
(* (it reads the object file and checks its bytes against the listed        *)
(* instruction words), and LENGTH mc = n is proved by LENGTH_CONV.          *)
(* ------------------------------------------------------------------------- *)

let ccall_code_lengths = ref ([]:(string*thm)list);;

let ccall_code_def_text file name =
  let s = ccall_read_file file in
  let n = String.length s in
  let pat = "\nlet "^name in
  let m = String.length pat in
  let is_id c = (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' ||
                (c >= 'a' && c <= 'z') || c = '\'' in
  let rec find j =
    if j + m >= n then failwith ("no upstream definition of "^name^" in "^file)
    else if String.sub s j m = pat && not(is_id s.[j+m]) then j+1
    else find (j+1) in
  let i = find 0 in
  let rec semis j =
    if j + 1 >= n then failwith ("unterminated definition of "^name)
    else if s.[j] = ';' && s.[j+1] = ';' then j+2 else semis (j+1) in
  String.sub s i (semis i - i);;

let ccall_code_length defs_dir file name =
  try assoc name !ccall_code_lengths with Failure _ ->
  let txt = ccall_code_def_text file name in
  let has sub = let ls = String.length sub and lt = String.length txt in
    let rec go j = j + ls <= lt && (String.sub txt j ls = sub || go (j+1)) in go 0 in
  if not(has "from_elf")
  then failwith ("code constant "^name^" is not defined from an object file") else
  let f = Filename.concat defs_dir (name^".ml") in
  let oc = open_out f in output_string oc (txt^"\n"); close_out oc;
  let old = !use_file_raise_failure in
  use_file_raise_failure := true;
  (try loadt f with e ->
     use_file_raise_failure := old;
     failwith ("loading "^f^": "^Printexc.to_string e));
  use_file_raise_failure := old;
  let def = try find (fun th -> try fst(dest_const(fst(strip_comb(lhs(snd(strip_forall(concl th))))))) = name
                                with Failure _ -> false) (definitions())
            with Failure _ -> failwith ("no definition of "^name^" after loading") in
  (* |- !args. LENGTH (mc args) = n  (args: pc, tables for relocated code) *)
  let avs,_ = strip_forall(concl def) in
  (* a definition stored as mc = \pc tables. ... is applied to its binders *)
  let rec expand (vs,th) =
    let r = rhs(concl th) in
    if is_abs r then
      let v = bndvar r in
      expand (vs @ [v], CONV_RULE (RAND_CONV BETA_CONV) (AP_THM th v))
    else vs,th in
  let avs,eq = expand (avs, SPEC_ALL def) in
  let lth = GENL avs (CONV_RULE (RAND_CONV (LENGTH_CONV ORELSEC
              (REWRITE_CONV[LENGTH; LENGTH_APPEND; LENGTH_BYTELIST_OF_NUM;
                             LENGTH_BYTELIST_OF_INT] THENC NUM_REDUCE_CONV)))
                      (AP_TERM `LENGTH:byte list->num` eq)) in
  ccall_code_lengths := (name,lth) :: !ccall_code_lengths;
  lth;;

(* Discharge every LENGTH premise of th (a theorem about goal) by the code   *)
(* constant; returns the new theorem, its expected conclusion and notes.     *)
let ccall_discharge_lengths defs_dir file th goal =
  itlist (fun h (th,goal,notes) ->
    try
      let v = fst(strip_comb(rand(lhs(snd(strip_forall h))))) in
      let name = fst(if is_var v then dest_var v else dest_const v) in
      let lth = ccall_code_length defs_dir file name in
      let c = fst(strip_comb(rand(lhs(snd(strip_forall(concl lth)))))) in
      let th',goal',h' =
        if is_var v then INST [c,v] th, vsubst [c,v] goal, vsubst [c,v] h
        else th,goal,h in
      let lth' = if is_forall h' then
                   (if aconv (concl lth) h' then EQ_MP (ALPHA (concl lth) h') lth
                    else failwith ("object length differs: "^string_of_term(concl lth)))
                 else PART_MATCH lhs lth (lhs h') in
      if not(aconv (concl lth') h') then
        failwith ("object length differs: "^string_of_term(concl lth')) else
      PROVE_HYP lth' th', goal',
      notes @ ["discharged "^string_of_term h^" from the object file"]
    with Failure m ->
      th, goal, notes @ ["premise kept: "^string_of_term h^" ("^m^")"])
   (hyp th) (th,goal,[]);;

(* ------------------------------------------------------------------------- *)
(* The run.  Writes a tab-separated table (one row per statement) and the   *)
(* C_CALL statements, both produced in this HOL session, and returns the    *)
(* proved theorems as (name, thm): <UPSTREAM_NAME>_CCALL_EQUIV for exact    *)
(* rows (|- ORIG <=> CCALL) and <UPSTREAM_NAME>_CCALL_IMP for corollaries   *)
(* (|- ORIG ==> CCALL).                                                     *)
(* ------------------------------------------------------------------------- *)

let ccall_one_line s =
  String.map (fun c -> if c = '\n' || c = '\t' then ' ' else c) s;;

let ccall_corpus_run ?(defs_dir="") dir out_tsv out_stmts =
  let defs_dir = if defs_dir = "" then Filename.dirname out_tsv else defs_dir in
  let proved = ref [] and kept = ref 0 in
  let files = List.sort compare (List.filter (fun f ->
      Filename.check_suffix f ".ml" &&
      not (List.mem f ["c_call.ml";"c_call_tactic.ml";"c_call_corpus.ml";"c_call_at.ml"]))
      (Array.to_list (Sys.readdir dir))) in
  let oc = open_out out_tsv and os = open_out out_stmts in
  output_string oc "file\tname\tkind\tresult\tseconds\torig_tokens\tccall_tokens\thyps\tform\treason\n";
  let counts = Hashtbl.create 8 in
  let bump k = Hashtbl.replace counts k (1 + try Hashtbl.find counts k with Not_found -> 0) in
  List.iter (fun f ->
    let path = Filename.concat dir f in
    List.iter (fun (name,txt) ->
      let kind = if String.length name > 5 &&
                    String.sub name (String.length name - 4) 4 = "SAFE"
                 then "SAFE" else "CORRECT" in
      let t0 = Sys.time() in
      let otok = ref 0 and ctok = ref 0 and nhyps = ref (-1) and cform = ref "" in
      let toks s = length (lex (explode s)) in
      let result,reason,cctxt =
        match txt with
          None -> "not covered","statement is computed, not a literal term",""
        | Some txt ->
          try
            let tm = try parse_term txt with e ->
              failwith ("parse failure: "^Printexc.to_string e) in
            let ths = map ASSUME (ccall_length_hyps_gen tm) in
            let cc,th,k,cf = ccall_prove_statement ths tm in
            cform := cf;
            (* sanity: the theorem is about exactly these two statements *)
            let goal = if String.sub k 0 5 = "exact" then mk_eq(tm,cc)
                       else mk_imp(tm,cc) in
            if not(aconv (concl th) goal) ||
               not(forall (fun h -> exists (aconv h) (map concl ths)) (hyp th))
            then failwith "internal: theorem does not match the statements";
            let res = if String.sub k 0 5 = "exact" then "exact" else "corollary" in
            let th,goal',notes = ccall_discharge_lengths defs_dir path th goal in
            let is_length_premise h =
              let h = snd(strip_forall h) in
              is_eq h && is_comb(lhs h) && is_numeral(rhs h) &&
              rator(lhs h) = `LENGTH:byte list->num` in
            if not(aconv (concl th) goal') ||
               not(forall is_length_premise (hyp th))
            then failwith "internal: discharged theorem does not match";
            nhyps := length(hyp th);
            (* A premise that survives is false for the real code (or the   *)
            (* code is not available): the row is then not covered, and the *)
            (* hypothetical theorem is not returned.                        *)
            let form = res in
            let res = if hyp th = [] then res else (incr kept; "not covered") in
            if hyp th = [] then
              proved := (name^(if res = "exact" then "_CCALL_EQUIV" else "_CCALL_IMP"),
                         th) :: !proved;
            let why = String.concat "; "
              ((if res = "not covered" then
                  ["statement-form "^form^" proved only under a code-length premise that could not be discharged"]
                else if res = "exact" then [] else
                  [String.sub k 11 (String.length k - 11)]) @ notes) in
            otok := toks (string_of_term tm); ctok := toks (string_of_term cc);
            res, why, string_of_term (rand(concl th))
          with Failure m ->
            let m = if String.length m > 12 && String.sub m 0 12 = "not covered:"
                    then String.sub m 13 (String.length m - 13) else m in
            "not covered", m, ""
          | e -> "not covered", "exception: "^Printexc.to_string e, "" in
      let dt = Sys.time() -. t0 in
      bump (kind^" "^result);
      Printf.fprintf oc "%s\t%s\t%s\t%s\t%.2f\t%d\t%d\t%s\t%s\t%s\n%!" f name kind result dt
        !otok !ctok (if !nhyps < 0 then "" else string_of_int !nhyps)
        (if result = "not covered" then "" else !cform) (ccall_one_line reason);
      if cctxt <> "" then
        Printf.fprintf os "### %s %s\n%s\n\n%!" name result cctxt)
      (ccall_statements_of_file path)) files;
  close_out oc; close_out os;
  let ks = List.sort compare (Hashtbl.fold (fun k v acc -> (k,v)::acc) counts []) in
  List.iter (fun (k,v) -> Printf.printf "CORPUS %s: %d\n%!" k v) ks;
  let proved = List.rev !proved in
  let names = map fst proved in
  if length (setify names) <> length names then failwith "duplicate theorem names";
  let closed = filter (fun (_,th) -> hyp th = []) proved in
  Printf.printf "CORPUS theorems: %d, with no hypotheses: %d, code constants defined: %d\n%!"
    (length proved) (length closed) (length !ccall_code_lengths);
  Printf.printf "CORPUS rows with an undischarged code-length premise (now not covered): %d\n%!" !kept;
  proved;;
