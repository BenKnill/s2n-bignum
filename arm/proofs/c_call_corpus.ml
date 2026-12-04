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
