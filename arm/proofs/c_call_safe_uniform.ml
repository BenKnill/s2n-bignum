(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* One SAFE interface shape for AArch64 and x86-64 (additive file).          *)
(*                                                                           *)
(* C_CALL_ARM_SAFE_U / C_CALL_ARM_SAFE_U_AT take exactly the parameters of   *)
(* C_CALL_X86_SAFE / C_CALL_X86_SAFE_AT (x86/proofs/c_call.ml), in the same  *)
(* order and with the same meaning:                                          *)
(*                                                                           *)
(*   mc stack args inputs outputs P Q precise e trace [pc sp returnaddress]  *)
(*                                                                           *)
(* P is an extra precondition, Q an extra postcondition, precise=F drops the *)
(* register and memory frame, e is the initial event list, and the events    *)
(* the call appends are trace pc base returnaddress, base = SP - stack (the  *)
(* lowest frame byte).  The structure mirrors X86_CALL_AT / X86_CALL_TRACE:  *)
(* ARM_CALL_AT is the call contract with a post predicate of pc base ra,     *)
(* ARM_CALL_TRACE the event clause.  The AArch64-specific content (X30 as   *)
(* return address, SP 16-byte alignment when stack > 0, the frame-overlap    *)
(* conditions, no return slot) is that of C_CALL_ARM_SAFE (c_call.ml).       *)
(*                                                                           *)
(* Bridges (proved below):                                                   *)
(*   C_CALL_ARM_SAFE_AT_UNIFORM, C_CALL_ARM_SAFE_UNIFORM: every existing     *)
(*     C_CALL_ARM_SAFE[_AT] statement equals a C_CALL_ARM_SAFE_U[_AT] one,   *)
(*     with trace = \pc base ra. f_events pc FRAME ra,                       *)
(*     FRAME = if stack = 0 then [] else [base,stack].                       *)
(*   C_CALL_ARM_SAFE_U_AT_ARM: conversely every U_AT statement with Q = T    *)
(*     equals a C_CALL_ARM_SAFE_AT one (sp is a parameter there).            *)
(*   C_CALL_ARM_SAFE_U_ARM: the same for the plain forms when stack > 0.    *)
(*     When stack = 0 the old f_events gets the frame [] and so cannot name  *)
(*     SP, while a U trace gets base = SP; only U ==> nothing is claimed.   *)
(*                                                                           *)
(* Load after arm/proofs/c_call_at.ml.  Written by Claude Opus 5.5.          *)
(* ========================================================================= *)

needs "arm/proofs/c_call_at.ml";;

let ARM_CALL_AT = new_definition
 `ARM_CALL_AT (precise:bool) (mc:byte list) (stack:num) (args:int64 list)
              (inputs:(int64#num)list) (outputs:(int64#num)list)
              (P:armstate->bool) (post:num->int64->int64->armstate->bool)
              (pc:num) (stackpointer:int64) (returnaddress:int64) <=>
    let base = word_sub stackpointer (word stack) in
    (~(stack = 0) ==> aligned 16 stackpointer) /\
    ALL (nonoverlapping (base,stack))
        (CONS (word pc,LENGTH mc) (APPEND inputs outputs)) /\
    ALL (nonoverlapping (word pc,LENGTH mc)) outputs
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS args s /\ P s)
         (\s. read PC s = returnaddress /\ post pc base returnaddress s)
         (if precise
          then MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
               MAYCHANGE (MAP (\(a,n). memory :> bytes(a,n))
                              (APPEND outputs
                                 (if stack = 0 then [] else [base,stack])))
          else \s s'. T)`;;

let ARM_CALL_TRACE = new_definition
 `ARM_CALL_TRACE (stack:num) (inputs:(int64#num)list) (outputs:(int64#num)list)
                 (e:uarch_event list)
                 (trace:num->int64->int64->uarch_event list)
                 (pc:num) (base:int64) (ra:int64) (s:armstate) <=>
    ?e2. read events s = APPEND e2 e /\ e2 = trace pc base ra /\
         memaccess_inbounds e2
           (APPEND inputs (APPEND outputs
              (if stack = 0 then [] else [base,stack])))
           (APPEND outputs (if stack = 0 then [] else [base,stack]))`;;

let C_CALL_ARM_SAFE_U_AT = new_definition
 `C_CALL_ARM_SAFE_U_AT mc stack args inputs outputs P Q precise e trace
                       pc stackpointer returnaddress <=>
    ARM_CALL_AT precise mc stack args inputs outputs
      (\s. P s /\ read events s = e)
      (\pc base ra s. Q s /\ ARM_CALL_TRACE stack inputs outputs e trace pc base ra s)
      pc stackpointer returnaddress`;;

let C_CALL_ARM_SAFE_U = new_definition
 `C_CALL_ARM_SAFE_U mc stack args inputs outputs P Q precise e trace <=>
    !pc stackpointer returnaddress.
      C_CALL_ARM_SAFE_U_AT mc stack args inputs outputs P Q precise e trace
                           pc stackpointer returnaddress`;;

(* ------------------------------------------------------------------------- *)
(* Bridges.                                                                  *)
(* ------------------------------------------------------------------------- *)

let C_CALL_ARM_SAFE_AT_UNIFORM = prove
 (`!mc stack args inputs outputs P framed f_events pc stackpointer returnaddress.
     C_CALL_ARM_SAFE_AT mc stack args inputs outputs P framed f_events
                        pc stackpointer returnaddress <=>
     !e. C_CALL_ARM_SAFE_U_AT mc stack args inputs outputs P (\s. T) framed e
           (\pc base ra. f_events pc (if stack = 0 then [] else [base,stack]) ra)
           pc stackpointer returnaddress`,
  REWRITE_TAC[C_CALL_ARM_SAFE_AT; C_CALL_ARM_SAFE_U_AT; ARM_CALL_AT;
              ARM_CALL_TRACE] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

let C_CALL_ARM_SAFE_UNIFORM = prove
 (`!mc stack args inputs outputs framed f_events.
     C_CALL_ARM_SAFE mc stack args inputs outputs framed f_events <=>
     !e. C_CALL_ARM_SAFE_U mc stack args inputs outputs (\s. T) (\s. T) framed e
           (\pc base ra. f_events pc (if stack = 0 then [] else [base,stack]) ra)`,
  REWRITE_TAC[C_CALL_ARM_SAFE_AT_THM; C_CALL_ARM_SAFE_AT_UNIFORM;
              C_CALL_ARM_SAFE_U] THEN
  MESON_TAC[]);;

(* Converse, _AT form: any trace, any stack (SP is a parameter of the old   *)
(* form, so its f_events may name the frame base directly).                 *)
let C_CALL_ARM_SAFE_U_AT_ARM = prove
 (`!mc stack args inputs outputs P framed trace pc stackpointer returnaddress.
     (!e. C_CALL_ARM_SAFE_U_AT mc stack args inputs outputs P (\s. T) framed e
            trace pc stackpointer returnaddress) <=>
     C_CALL_ARM_SAFE_AT mc stack args inputs outputs P framed
       (\pc' frame ra'. trace pc' (word_sub stackpointer (word stack)) ra')
       pc stackpointer returnaddress`,
  REWRITE_TAC[C_CALL_ARM_SAFE_AT_UNIFORM] THEN
  REWRITE_TAC[C_CALL_ARM_SAFE_U_AT; ARM_CALL_AT; ARM_CALL_TRACE] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

(* Converse, plain form: exact when the routine has a frame.                *)
let C_CALL_ARM_SAFE_U_ARM = prove
 (`!mc stack args inputs outputs framed trace.
     ~(stack = 0)
     ==> ((!e. C_CALL_ARM_SAFE_U mc stack args inputs outputs (\s. T) (\s. T)
                 framed e trace) <=>
          C_CALL_ARM_SAFE mc stack args inputs outputs framed
            (\pc frame ra. trace pc (FST(HD frame)) ra))`,
  SIMP_TAC[C_CALL_ARM_SAFE_UNIFORM; HD; FST; ETA_AX]);;

(* stack = 0: the bridge with the frame argument evaluated.                 *)
let C_CALL_ARM_SAFE_UNIFORM_LEAF = prove
 (`!mc args inputs outputs framed f_events.
     C_CALL_ARM_SAFE mc 0 args inputs outputs framed f_events <=>
     !e. C_CALL_ARM_SAFE_U mc 0 args inputs outputs (\s. T) (\s. T) framed e
           (\pc base ra. f_events pc [] ra)`,
  REWRITE_TAC[C_CALL_ARM_SAFE_UNIFORM]);;

(* ------------------------------------------------------------------------- *)
(* Restating C_CALL_ARM SAFE statements (untrusted term construction; every *)
(* result is a theorem checked against the expected statement).             *)
(*                                                                           *)
(* Input: a statement  ?f. !vs. [H ==>] C_CALL_ARM_SAFE[_AT] ...             *)
(*                                       (f a1 .. ak) [pc sp ra]            *)
(* Level 1 (always exact): rewrite with the two bridges and evaluate the     *)
(*   frame for a numeral stack:  ?f. !vs. [H ==>] !e. C_CALL_ARM_SAFE_U[_AT] *)
(*   ... e (\pc base ra. f a1..ak pc FRAME ra) [pc sp ra].                   *)
(* Level 2 (x86 shape):  ?f'. !e vs. [H ==>] C_CALL_ARM_SAFE_U[_AT] ...      *)
(*   e (f' a1..ak) [pc sp ra], f' of type ..->num->int64->int64->events:    *)
(*   exact when FRAME = [base,n] (n > 0), one-way (level 1 ==> level 2)      *)
(*   when FRAME = [] (stack 0), since f' may then depend on base = SP.       *)
(* ------------------------------------------------------------------------- *)

let CCALL_FRAME_COND_CONV tm =
  let g,_ = dest_cond tm in
  if is_eq g && rand g = `0` && is_numeral(lhand g)
  then (RATOR_CONV(RATOR_CONV(RAND_CONV NUM_EQ_CONV)) THENC
        GEN_REWRITE_CONV I [COND_CLAUSES]) tm
  else failwith "CCALL_FRAME_COND_CONV";;

let CCALL_UNIFORM_L1_CONV =
  PURE_REWRITE_CONV[C_CALL_ARM_SAFE_UNIFORM; C_CALL_ARM_SAFE_AT_UNIFORM] THENC
  ONCE_DEPTH_CONV CCALL_FRAME_COND_CONV;;

(* Level-1 term -> (level-2 term, forward witness, backward witness option) *)
let ccall_uniform_l2_term l1 =
  let fv,body = dest_exists l1 in
  let vs0,b = strip_forall body in
  (* the bridge's !e follows H ==> ; with no H, strip_forall took it too *)
  let vs,hyp,ev,ucore =
    if is_imp b then let ev,u = dest_forall(rand b) in vs0,Some(lhand b),ev,u
    else if vs0 = [] then failwith "ccall_uniform_l2_term: no event variable"
    else let vs,evl = chop_list (length vs0 - 1) vs0 in vs,None,hd evl,b in
  let hd,uargs = strip_comb ucore in
  let n = fst(dest_const hd) in
  if n <> "C_CALL_ARM_SAFE_U" && n <> "C_CALL_ARM_SAFE_U_AT"
  then failwith "ccall_uniform_l2_term: not a uniform SAFE form" else
  let lam = el 9 uargs in
  let lvs,lb = strip_abs lam in
  if length lvs <> 3 then failwith "ccall_uniform_l2_term: trace shape" else
  let [lpc;lbase;lra] = lvs in
  let fhead,allargs = strip_comb lb in
  let k = length allargs - 3 in
  if k < 0 then failwith "ccall_uniform_l2_term: trace arity" else
  let as_,rest = chop_list k allargs in
  let [tpc;tframe;tra] = rest in
  let fapp = list_mk_comb(fhead,as_) in
  if fhead <> fv || tpc <> lpc || tra <> lra ||
     not(forall is_var as_) || length(setify as_) <> length as_ ||
     exists (fun a -> mem a [lpc;lbase;lra]) as_
  then failwith "ccall_uniform_l2_term: trace is not f a1..ak applied" else
  let ty = itlist mk_fun_ty (map type_of as_)
             `:num->int64->int64->uarch_event list` in
  let fv' = mk_var(fst(dest_var fv),ty) in
  let ucore' = list_mk_comb(hd, (fst(chop_list 9 uargs)) @
                 [list_mk_comb(fv',as_)] @ snd(chop_list 10 uargs)) in
  let b' = match hyp with Some h -> mk_imp(h,ucore') | None -> ucore' in
  let l2 = mk_exists(fv', list_mk_forall(ev::vs, b')) in
  let avoid = fv::fv'::as_ in
  let pc' = variant avoid (mk_var("pc",`:num`))
  and bs' = variant avoid (mk_var("base",`:int64`))
  and fr' = variant avoid (mk_var("frame",`:(int64#num)list`))
  and ra' = variant avoid (mk_var("ra",`:int64`)) in
  let wfwd = list_mk_abs(as_ @ [pc';bs';ra'],
               list_mk_comb(fapp,[pc'; vsubst[bs',lbase] tframe; ra'])) in
  let exact = (try let [p] = dest_list tframe in fst(dest_pair p) = lbase
               with _ -> false) in
  let wbwd = if not exact then None else
    Some(list_mk_abs(as_ @ [pc';fr';ra'],
           list_mk_comb(fv',as_ @
             [pc'; mk_comb(`FST:int64#num->int64`,
                           mk_comb(`HD:(int64#num)list->int64#num`,fr')); ra']))) in
  l2, fv, fv', wfwd, wbwd;;

(* Proves l1 <=> l2 (exact) or l1 ==> l2 (one-way).  Fails if l2 is not the  *)
(* matching statement; used on altered l2 for the negative tests.           *)
let CCALL_UNIFORM_L2_TAC fv fv' wfwd wbwd =
  let fwd =
    DISCH_THEN(X_CHOOSE_THEN fv ASSUME_TAC) THEN EXISTS_TAC wfwd THEN
    POP_ASSUM MP_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN(fun th -> REPEAT GEN_TAC THEN
      MATCH_ACCEPT_TAC(PURE_REWRITE_RULE[RIGHT_IMP_FORALL_THM] th)) in
  match wbwd with
    None -> fwd
  | Some w ->
      EQ_TAC THENL
       [fwd;
        DISCH_THEN(X_CHOOSE_THEN fv' ASSUME_TAC) THEN EXISTS_TAC w THEN
        POP_ASSUM MP_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        PURE_REWRITE_TAC[HD; FST; ETA_AX] THEN
        DISCH_THEN(fun th -> REPEAT GEN_TAC THEN
          PURE_REWRITE_TAC[RIGHT_IMP_FORALL_THM] THEN REPEAT GEN_TAC THEN
          MATCH_ACCEPT_TAC th)];;

(* cc: a C_CALL_ARM SAFE statement.  Returns (l1 thm |- cc <=> l1,           *)
(* l2 thm |- cc <=> l2 or |- cc ==> l2, "exact" | "one-way").                *)
let CCALL_UNIFORM_SAFE cc =
  let th1 = CCALL_UNIFORM_L1_CONV cc in
  let l1 = rhs(concl th1) in
  let l2,fv,fv',wfwd,wbwd = ccall_uniform_l2_term l1 in
  match wbwd with
    Some _ ->
      let th2 = prove(mk_eq(l1,l2), CCALL_UNIFORM_L2_TAC fv fv' wfwd wbwd) in
      th1, TRANS th1 th2, "exact"
  | None ->
      let th2 = prove(mk_imp(l1,l2), CCALL_UNIFORM_L2_TAC fv fv' wfwd wbwd) in
      th1, IMP_TRANS (fst(EQ_IMP_RULE th1)) th2, "one-way";;

(* Given |- ORIG <=> CCALL (or ==>), the uniform restatement of ORIG:       *)
(* (|- ORIG <=> l1, |- ORIG <=> l2 or ORIG ==> l2, kind).                    *)
let CCALL_UNIFORM_OF_EQUIV eq =
  let cc = rand(concl eq) in
  let th1,th2,k = CCALL_UNIFORM_SAFE cc in
  let orig_exact = is_eq(concl eq) in
  let l1 = if orig_exact then TRANS eq th1
           else IMP_TRANS eq (fst(EQ_IMP_RULE th1)) in
  let l2 = if orig_exact && is_eq(concl th2) then TRANS eq th2
           else IMP_TRANS (if orig_exact then fst(EQ_IMP_RULE eq) else eq)
                          (if is_eq(concl th2) then fst(EQ_IMP_RULE th2) else th2) in
  let k = if orig_exact then k else "one-way" in
  l1, l2, k;;
