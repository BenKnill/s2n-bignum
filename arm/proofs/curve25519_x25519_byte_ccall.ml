(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* X25519 (curve25519_x25519_byte) restated through C_CALL_ARM.             *)
(*                                                                           *)
(* 1. Load the existing proof file (proves the original theorems).          *)
(* 2. Prove |- ORIGINAL <=> C_CALL form from the two statements and         *)
(*    |- LENGTH curve25519_x25519_byte_mc = 10232 only (CCALL_EQUIV_ARM).    *)
(* 3. Obtain the C_CALL theorems by EQ_MP from the original theorems.       *)
(* 4. Write printed statements and audit-surface measures to $CCALL_OUT.    *)
(* ========================================================================= *)

loadt "arm/proofs/curve25519_x25519_byte.ml";;
needs "arm/proofs/c_call_restate.ml";;

let ccall_out = try Sys.getenv "CCALL_OUT" with Not_found -> ".";;

let ccall_x25_results = ref [];;

let ccall_x25_step name th =
  try
    let t0 = Sys.time() in
    let eq,kind,ccth = CCALL_RESTATE CURVE25519_X25519_BYTE_EXEC th in
    Printf.printf "CCALL %s kind=%s cpu=%.2f\n%!" name kind (Sys.time() -. t0);
    Printf.printf "CCALL %s equivalence hyps=%d\n%s\n%!" name
      (length(hyp eq)) (string_of_thm eq);
    Printf.printf "CCALL %s theorem hyps=%d\n%s\n%!" name
      (length(hyp ccth)) (string_of_thm ccth);
    ccall_x25_results := (name,(eq,kind,ccth)) :: !ccall_x25_results
  with e -> Printf.printf "CCALL ERROR %s: %s\n%!" name (Printexc.to_string e);;

ccall_x25_step "CORRECT" CURVE25519_X25519_BYTE_SUBROUTINE_CORRECT;;
ccall_x25_step "SAFE" CURVE25519_X25519_BYTE_SUBROUTINE_SAFE;;

let CURVE25519_X25519_BYTE_CCALL_EQUIV,CURVE25519_X25519_BYTE_CCALL =
  let eq,_,th = assoc "CORRECT" !ccall_x25_results in eq,th;;
let CURVE25519_X25519_BYTE_SAFE_CCALL_EQUIV,CURVE25519_X25519_BYTE_SAFE_CCALL =
  let eq,_,th = assoc "SAFE" !ccall_x25_results in eq,th;;

(try
  ccall_surface ccall_out
   ["before_correct",concl CURVE25519_X25519_BYTE_SUBROUTINE_CORRECT;
    "after_correct",concl CURVE25519_X25519_BYTE_CCALL;
    "def_c_call_arm",concl C_CALL_ARM;
    "before_safe",concl CURVE25519_X25519_BYTE_SUBROUTINE_SAFE;
    "after_safe",concl CURVE25519_X25519_BYTE_SAFE_CCALL;
    "def_c_call_arm_safe",concl C_CALL_ARM_SAFE];
  Printf.printf "CCALL surface written to %s\n%!" ccall_out
 with e -> Printf.printf "CCALL ERROR surface: %s\n%!" (Printexc.to_string e));;

Printf.printf "CCALL axioms: %s\n%!"
  (String.concat "; " (map string_of_thm (axioms())));;
check_axioms ();;
print_endline "CCALL check_axioms passed";;

(* md5 of the source files this session was built from, as found on disk at *)
(* run time (the binary runs from the repository root).                     *)
List.iter (fun f ->
    Printf.printf "CCALL md5 %s %s\n%!" f
      (try Digest.to_hex (Digest.file f) with _ -> "unreadable"))
  ["arm/proofs/c_call.ml"; "arm/proofs/c_call_tactic.ml";
   "arm/proofs/c_call_restate.ml"; "arm/proofs/curve25519_x25519_byte_ccall.ml";
   "arm/proofs/curve25519_x25519_byte.ml"];;
