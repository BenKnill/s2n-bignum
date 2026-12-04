(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* X25519 (curve25519_x25519_byte) SAFE restated in the uniform SAFE shape   *)
(* (C_CALL_ARM_SAFE_U, the parameter list of C_CALL_X86_SAFE), through the   *)
(* bridges of arm/proofs/c_call_safe_uniform.ml, plus negative tests.       *)
(* Additive: loads the existing C_CALL session unchanged.  Claude Opus 5.5. *)
(* ========================================================================= *)

loadt "arm/proofs/curve25519_x25519_byte_ccall.ml";;
needs "arm/proofs/c_call_safe_uniform.ml";;

let ccall_u_print name th =
  Printf.printf "CCALLU %s hyps=%d\n%s\n%!" name (length(hyp th)) (string_of_thm th);;

List.iter (fun (n,th) -> ccall_u_print n th)
  ["C_CALL_ARM_SAFE_AT_UNIFORM",C_CALL_ARM_SAFE_AT_UNIFORM;
   "C_CALL_ARM_SAFE_UNIFORM",C_CALL_ARM_SAFE_UNIFORM;
   "C_CALL_ARM_SAFE_U_AT_ARM",C_CALL_ARM_SAFE_U_AT_ARM;
   "C_CALL_ARM_SAFE_U_ARM",C_CALL_ARM_SAFE_U_ARM;
   "C_CALL_ARM_SAFE_UNIFORM_LEAF",C_CALL_ARM_SAFE_UNIFORM_LEAF];;

(* |- ORIG <=> level 1, |- ORIG <=> level 2 (x86 shape), then the theorems   *)
let CURVE25519_X25519_BYTE_SAFE_U_EQUIV_L1,
    CURVE25519_X25519_BYTE_SAFE_U_EQUIV, ccall_u_x25_kind =
  CCALL_UNIFORM_OF_EQUIV CURVE25519_X25519_BYTE_SAFE_CCALL_EQUIV;;

let CURVE25519_X25519_BYTE_SAFE_U =
  EQ_MP CURVE25519_X25519_BYTE_SAFE_U_EQUIV CURVE25519_X25519_BYTE_SUBROUTINE_SAFE;;

(* the same theorem again, from the existing C_CALL_ARM_SAFE theorem alone   *)
let CURVE25519_X25519_BYTE_SAFE_U_FROM_CCALL =
  let _,th2,_ = CCALL_UNIFORM_SAFE (concl CURVE25519_X25519_BYTE_SAFE_CCALL) in
  EQ_MP th2 CURVE25519_X25519_BYTE_SAFE_CCALL;;

Printf.printf "CCALLU X25519 kind=%s\n%!" ccall_u_x25_kind;;
ccall_u_print "X25519_SAFE_U_EQUIV_L1" CURVE25519_X25519_BYTE_SAFE_U_EQUIV_L1;;
ccall_u_print "X25519_SAFE_U_EQUIV" CURVE25519_X25519_BYTE_SAFE_U_EQUIV;;
ccall_u_print "X25519_SAFE_U" CURVE25519_X25519_BYTE_SAFE_U;;
Printf.printf "CCALLU X25519 lhs_is_upstream=%b same_from_ccall=%b\n%!"
  (lhand(concl CURVE25519_X25519_BYTE_SAFE_U_EQUIV) =
   concl CURVE25519_X25519_BYTE_SUBROUTINE_SAFE)
  (aconv (concl CURVE25519_X25519_BYTE_SAFE_U_FROM_CCALL)
         (concl CURVE25519_X25519_BYTE_SAFE_U));;

(* ------------------------------------------------------------------------- *)
(* Negative tests: altered level-2 statements; the bridge tactic must fail. *)
(* A failure is only a failure of this tactic, not a proof that the altered *)
(* statement is inequivalent (or unprovable).                               *)
(* ------------------------------------------------------------------------- *)

let ccall_u_negative label alter =
  let cc = concl CURVE25519_X25519_BYTE_SAFE_CCALL in
  let th1 = CCALL_UNIFORM_L1_CONV cc in
  let l1 = rhs(concl th1) in
  let l2,fv,fv',wfwd,wbwd = ccall_uniform_l2_term l1 in
  let l2' = alter l2 in
  if l2' = l2 && label <> "control-unaltered" then
    Printf.printf "CCALLU NEG %s ERROR alteration did nothing\n%!" label else
  let try_goal g tac =
    try ignore(prove(g,tac)); "PROVED" with Failure m -> "tactic failed" in
  let r1 = try_goal (mk_eq(l1,l2')) (CCALL_UNIFORM_L2_TAC fv fv' wfwd wbwd) in
  let r2 = try_goal (mk_imp(l1,l2')) (CCALL_UNIFORM_L2_TAC fv fv' wfwd None) in
  Printf.printf "CCALLU NEG %s equiv: %s; one-way: %s\n%s\n%!" label r1 r2
    (string_of_term l2');;

let ccall_u_subst_arg i newarg tm =
  (* replace argument i (0-based) of the C_CALL_ARM_SAFE_U application,     *)
  (* rebuilding the binders (subst would not act under them)                *)
  let fv,body = dest_exists tm in
  let vs,b = strip_forall body in
  let h,c = if is_imp b then Some(lhand b),rand b else None,b in
  let hd,args = strip_comb c in
  if fst(dest_const hd) <> "C_CALL_ARM_SAFE_U" then failwith "ccall_u_subst_arg" else
  let args' = map (fun (j,a) -> if j = i then newarg a else a)
                  (zip (0--(length args - 1)) args) in
  let c' = list_mk_comb(hd,args') in
  mk_exists(fv,list_mk_forall(vs,match h with Some h -> mk_imp(h,c') | None -> c'));;

ccall_u_negative "control-unaltered" (fun t -> t);;
ccall_u_negative "dropped-output-buffer"
  (ccall_u_subst_arg 4 (fun _ -> `[]:(int64#num)list`));;
ccall_u_negative "wrong-frame-size-368"
  (ccall_u_subst_arg 1 (fun _ -> `368`));;
ccall_u_negative "input-buffer-31-bytes"
  (ccall_u_subst_arg 3 (fun a ->
     match dest_list a with
       [x;y] -> mk_list([x; mk_pair(fst(dest_pair y),`31`)],type_of x)
     | _ -> failwith "inputs"));;

(* The frame case split is needed: the bridge with [base,stack] in place of *)
(* (if stack = 0 then [] else [base,stack]) is not proved by the same proof. *)
let () =
  let g = `!mc stack args inputs outputs P framed f_events pc stackpointer returnaddress.
     C_CALL_ARM_SAFE_AT mc stack args inputs outputs P framed f_events
                        pc stackpointer returnaddress <=>
     !e. C_CALL_ARM_SAFE_U_AT mc stack args inputs outputs P (\s. T) framed e
           (\pc base ra. f_events pc [base,stack] ra)
           pc stackpointer returnaddress` in
  let r = try ignore(prove(g,
            REWRITE_TAC[C_CALL_ARM_SAFE_AT; C_CALL_ARM_SAFE_U_AT; ARM_CALL_AT;
                        ARM_CALL_TRACE] THEN
            CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[])); "PROVED"
          with Failure _ -> "tactic failed" in
  Printf.printf "CCALLU NEG bridge-without-frame-case-split: %s\n%!" r;;

Printf.printf "CCALLU axioms (%d): %s\n%!" (length(axioms()))
  (String.concat "; " (map string_of_thm (axioms())));;
check_axioms ();;
print_endline "CCALLU check_axioms passed";;

List.iter (fun f ->
    Printf.printf "CCALLU md5 %s %s\n%!" f
      (try Digest.to_hex (Digest.file f) with _ -> "unreadable"))
  ["arm/proofs/c_call.ml"; "arm/proofs/c_call_tactic.ml"; "arm/proofs/c_call_at.ml";
   "arm/proofs/c_call_restate.ml"; "arm/proofs/c_call_safe_uniform.ml";
   "arm/proofs/curve25519_x25519_byte_ccall.ml";
   "arm/proofs/curve25519_x25519_byte_ccall_uniform.ml";
   "arm/proofs/curve25519_x25519_byte.ml"];;
