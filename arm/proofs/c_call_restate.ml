(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Restating a loaded SUBROUTINE theorem through C_CALL_ARM, and measuring  *)
(* the audit surface (tokens by the HOL Light lexer, distinct constants).   *)
(* ========================================================================= *)

needs "arm/proofs/c_call_tactic.ml";;

(* (|- ORIG <=> CCALL or ORIG ==> CCALL, kind, |- CCALL).  The equivalence  *)
(* is proved from the two statements and |- LENGTH mc = n only.            *)
let CCALL_RESTATE exec th =
  let tm = concl th in
  let lens = ccall_length_hyps tm in
  let lths = map (fun l -> prove(l,
      (REWRITE_TAC[fst exec] THEN CONV_TAC NUM_REDUCE_CONV) ORELSE
      (CONV_TAC(LAND_CONV LENGTH_CONV) THEN CONV_TAC NUM_REDUCE_CONV))) lens in
  let cc = ccall_of_arm tm in
  let eq,kind = CCALL_EQUIV_ARM (map ASSUME lens) tm cc in
  let eq = itlist PROVE_HYP lths eq in
  if hyp eq <> [] then failwith "CCALL_RESTATE: hypotheses left" else
  let ccth = if is_eq(concl eq) then EQ_MP eq th else MP eq th in
  eq, kind, ccth;;

let ccall_tokens s = length (lex (explode s));;

let ccall_constants tm =
  let syntax = ["NUMERAL";"BIT0";"BIT1";"_0"] in
  setify (filter (fun c -> not(mem c syntax))
            (map (fst o dest_const) (find_terms is_const tm)));;

let ccall_write file s =
  let oc = open_out file in output_string oc s; close_out oc;;

(* Write printed statements and a table of measures into dir *)
let ccall_surface dir rows =
  (* rows: (label, term) *)
  let oc = open_out (Filename.concat dir "surface.tsv") in
  output_string oc "label\ttokens\tdistinct_constants\tconstants\n";
  List.iter (fun (label,tm) ->
    let s = string_of_term tm in
    ccall_write (Filename.concat dir (label^".txt")) (s^"\n");
    let cs = ccall_constants tm in
    Printf.fprintf oc "%s\t%d\t%d\t%s\n" label (ccall_tokens s) (length cs)
      (String.concat " " cs)) rows;
  close_out oc;;
