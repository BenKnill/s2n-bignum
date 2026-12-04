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

needs "arm/proofs/c_call_tactic.ml";;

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
(* The run.  Writes a tab-separated table (one row per statement) and the   *)
(* C_CALL statements, both produced in this HOL session.                    *)
(* ------------------------------------------------------------------------- *)

let ccall_one_line s =
  String.map (fun c -> if c = '\n' || c = '\t' then ' ' else c) s;;

let ccall_corpus_run dir out_tsv out_stmts =
  let files = List.sort compare (List.filter (fun f ->
      Filename.check_suffix f ".ml" &&
      not (List.mem f ["c_call.ml";"c_call_tactic.ml";"c_call_corpus.ml"]))
      (Array.to_list (Sys.readdir dir))) in
  let oc = open_out out_tsv and os = open_out out_stmts in
  output_string oc "file\tname\tkind\tresult\tseconds\torig_tokens\tccall_tokens\treason\n";
  let counts = Hashtbl.create 8 in
  let bump k = Hashtbl.replace counts k (1 + try Hashtbl.find counts k with Not_found -> 0) in
  List.iter (fun f ->
    let path = Filename.concat dir f in
    List.iter (fun (name,txt) ->
      let kind = if String.length name > 5 &&
                    String.sub name (String.length name - 4) 4 = "SAFE"
                 then "SAFE" else "CORRECT" in
      let t0 = Sys.time() in
      let otok = ref 0 and ctok = ref 0 in
      let toks s = length (lex (explode s)) in
      let result,reason,cctxt =
        match txt with
          None -> "not covered","statement is computed, not a literal term",""
        | Some txt ->
          try
            let tm = try parse_term txt with e ->
              failwith ("parse failure: "^Printexc.to_string e) in
            let cc = try ccall_of_arm tm with Failure m -> failwith m in
            let ths = map ASSUME (ccall_length_hyps tm) in
            let th,k = CCALL_EQUIV_ARM ths tm cc in
            (* sanity: the theorem is about exactly these two statements *)
            let goal = if String.sub k 0 5 = "exact" then mk_eq(tm,cc)
                       else mk_imp(tm,cc) in
            if not(aconv (concl th) goal) ||
               not(forall (fun h -> exists (aconv h) (map concl ths)) (hyp th))
            then failwith "internal: theorem does not match the statements";
            let res = if String.sub k 0 5 = "exact" then "exact" else "corollary" in
            let why = if res = "exact" then
                        (if ths = [] then "" else
                         "under "^string_of_term(concl(hd ths)))
                      else String.sub k 11 (String.length k - 11) in
            otok := toks (string_of_term tm); ctok := toks (string_of_term cc);
            res, why, string_of_term cc
          with Failure m ->
            let m = if String.length m > 12 && String.sub m 0 12 = "not covered:"
                    then String.sub m 13 (String.length m - 13) else m in
            "not covered", m, ""
          | e -> "not covered", "exception: "^Printexc.to_string e, "" in
      let dt = Sys.time() -. t0 in
      bump (kind^" "^result);
      Printf.fprintf oc "%s\t%s\t%s\t%s\t%.2f\t%d\t%d\t%s\n%!" f name kind result dt
        !otok !ctok (ccall_one_line reason);
      if cctxt <> "" then
        Printf.fprintf os "### %s %s\n%s\n\n%!" name result cctxt)
      (ccall_statements_of_file path)) files;
  close_out oc; close_out os;
  let ks = List.sort compare (Hashtbl.fold (fun k v acc -> (k,v)::acc) counts []) in
  List.iter (fun (k,v) -> Printf.printf "CORPUS %s: %d\n%!" k v) ks;;
