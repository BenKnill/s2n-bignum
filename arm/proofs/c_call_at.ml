(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* C_CALL_ARM_AT: the C_CALL_ARM contract at given call addresses.           *)
(*                                                                           *)
(* C_CALL_ARM quantifies pc, stackpointer and returnaddress inside, so a     *)
(* side condition about them (a PC-relative table: adrp_within_bounds        *)
(* (word tables) (word (pc + k)); code disjoint from a read-only buffer;     *)
(* code that depends on pc) cannot be stated.  The _AT forms take the three  *)
(* addresses as parameters, so such conditions are stated outside:          *)
(*                                                                           *)
(*   !args pc stackpointer returnaddress.                                    *)
(*     side_conditions ==> C_CALL_ARM_AT mc stack args inputs outputs P Q    *)
(*                                       pc stackpointer returnaddress       *)
(*                                                                           *)
(* The bodies are those of C_CALL_ARM / C_CALL_ARM_SAFE (arm/proofs/c_call.ml,*)
(* AAPCS64 clause map there); C_CALL_ARM_AT_THM and C_CALL_ARM_SAFE_AT_THM   *)
(* prove that the plain forms are the _AT forms for all addresses.           *)
(* Load after arm/proofs/c_call_tactic.ml.                                   *)
(* ========================================================================= *)

needs "arm/proofs/c_call_tactic.ml";;

let C_CALL_ARM_AT = new_definition
 `C_CALL_ARM_AT (mc:byte list) (stack:num) (args:int64 list)
                (inputs:(int64#num)list) (outputs:(int64#num)list)
                (P:armstate->bool) (Q:armstate->bool)
                (pc:num) (stackpointer:int64) (returnaddress:int64) <=>
    (~(stack = 0) ==> aligned 16 stackpointer) /\
    ALL (nonoverlapping (word_sub stackpointer (word stack),stack))
        (CONS (word pc,LENGTH mc) (APPEND inputs outputs)) /\
    ALL (nonoverlapping (word pc,LENGTH mc)) outputs
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS args s /\ P s)
         (\s. read PC s = returnaddress /\ Q s)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE (MAP (\(a,n). memory :> bytes(a,n))
                         (CONS (word_sub stackpointer (word stack),stack)
                               outputs)))`;;

let C_CALL_ARM_SAFE_AT = new_definition
 `C_CALL_ARM_SAFE_AT (mc:byte list) (stack:num) (args:int64 list)
                     (inputs:(int64#num)list) (outputs:(int64#num)list)
                     (P:armstate->bool) (framed:bool)
                     (f_events:num->(int64#num)list->int64->uarch_event list)
                     (pc:num) (stackpointer:int64) (returnaddress:int64) <=>
  !e. let frame = if stack = 0 then []
                  else [word_sub stackpointer (word stack),stack] in
    (~(stack = 0) ==> aligned 16 stackpointer) /\
    ALL (nonoverlapping (word_sub stackpointer (word stack),stack))
        (CONS (word pc,LENGTH mc) (APPEND inputs outputs)) /\
    ALL (nonoverlapping (word pc,LENGTH mc)) outputs
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X30 s = returnaddress /\
              C_ARGUMENTS args s /\ P s /\ read events s = e)
         (\s. read PC s = returnaddress /\
              ?e2. read events s = APPEND e2 e /\
                   e2 = f_events pc frame returnaddress /\
                   memaccess_inbounds e2 (APPEND inputs (APPEND outputs frame))
                                         (APPEND outputs frame))
         (if framed
          then MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
               MAYCHANGE (MAP (\(a,n). memory :> bytes(a,n))
                              (APPEND outputs frame))
          else \s s'. T)`;;

let C_CALL_ARM_AT_THM = prove
 (`!mc stack args inputs outputs P Q.
     C_CALL_ARM mc stack args inputs outputs P Q <=>
     !pc stackpointer returnaddress.
       C_CALL_ARM_AT mc stack args inputs outputs P Q pc stackpointer returnaddress`,
  REWRITE_TAC[C_CALL_ARM; C_CALL_ARM_AT]);;

let C_CALL_ARM_SAFE_AT_THM = prove
 (`!mc stack args inputs outputs framed f_events.
     C_CALL_ARM_SAFE mc stack args inputs outputs framed f_events <=>
     !pc stackpointer returnaddress.
       C_CALL_ARM_SAFE_AT mc stack args inputs outputs (\s. T) framed f_events
                          pc stackpointer returnaddress`,
  REWRITE_TAC[C_CALL_ARM_SAFE; C_CALL_ARM_SAFE_AT] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN MESON_TAC[]);;

(* Code-length premises, generalized over the code's arguments (relocated   *)
(* code such as curve25519_x25519base_mc pc tables), so that they rewrite   *)
(* under the binders of the _AT statement.                                  *)
let ccall_length_hyps_gen tm =
  map (fun h -> list_mk_forall(filter is_var (snd(strip_comb(rand(lhs h)))),h))
      (ccall_length_hyps tm);;

(* ------------------------------------------------------------------------- *)
(* Equivalence: unfold the _AT constants, then the plain decision procedure. *)
(* ------------------------------------------------------------------------- *)

let CCALL_AT_UNFOLD_CONV = REWRITE_CONV[C_CALL_ARM_AT; C_CALL_ARM_SAFE_AT];;

let CCALL_EQUIV_ARM_AT ths orig cc =
  let thu = CCALL_AT_UNFOLD_CONV cc in
  let th,k = CCALL_EQUIV_ARM ths orig (rand(concl thu)) in
  if is_eq(concl th) && String.sub k 0 5 = "exact" then TRANS th (SYM thu), k
  else IMP_TRANS th (snd(EQ_IMP_RULE thu)), k;;

(* ------------------------------------------------------------------------- *)
(* Untrusted translator to the _AT form.  Applies only when the original has *)
(* hypotheses the plain form cannot state: ones mentioning pc/sp/ra that are *)
(* not the standard alignment or frame/code separations, or code separation *)
(* from a region that is neither an output nor the frame.                   *)
(* ------------------------------------------------------------------------- *)

let ccall_of_arm_at tm =
  let is_safe = is_exists tm in
  let fv,body0 = if is_safe then let f,b = dest_exists tm in Some f,b else None,tm in
  let vs,bod = strip_forall body0 in
  let hyp,ens = if is_imp bod then dest_imp bod else `T`,bod in
  if not(ccall_head_is "ensures" ens) then failwith "_AT translator: not ensures" else
  let ens_hd,[step;pre;post;frame] = strip_comb ens in
  let s0,preb = dest_abs pre in
  let pcs = conjuncts preb in
  let abl = find (ccall_head_is "aligned_bytes_loaded") pcs in
  let [_;wpc;mc] = snd(strip_comb abl) in
  let pcv = rand wpc in
  let spv = try Some(rand(find (ccall_reg_eq "SP") pcs)) with Failure _ -> None in
  let rav = rand(find (ccall_reg_eq "X30") pcs) in
  let mentions_sp t = match spv with Some v -> vfree_in v t | None -> false in
  let addr t = vfree_in pcv t || vfree_in rav t || mentions_sp t in
  let hyps =
    let h' = rand(concl(REWRITE_CONV[ALLPAIRS; PAIRWISE; ALL; AND_CLAUSES] hyp)) in
    let hs = if h' = `T` then [] else conjuncts h' in
    flat(map (fun h ->
      if ccall_head_is "ALL" h && ccall_head_is "nonoverlapping" (rand(rator h)) &&
         can dest_list (rand h)
      then map (fun x -> mk_comb(rand(rator h),x)) (dest_list(rand h))
      else [h]) hs) in
  let is_code r = (try fst(dest_pair r) = wpc with Failure _ -> false) in
  let is_frame r = (try mentions_sp (fst(dest_pair r)) with Failure _ -> false) in
  let std h =
    (match spv with Some v -> h = mk_comb(`(aligned 16):int64->bool`,v) | None -> false) ||
    (ccall_head_is "nonoverlapping" h &&
     (is_code(lhand h) || is_code(rand h) || is_frame(lhand h) || is_frame(rand h))) in
  let resid_addr = filter (fun h -> not(std h) && addr h) hyps in
  let kept = filter (fun h -> not(mem h resid_addr)) hyps in
  (* SAFE: precondition conjuncts beyond the standard ones become P *)
  let std_pre c = c = abl || ccall_reg_eq "PC" c || ccall_reg_eq "SP" c ||
                  ccall_reg_eq "X30" c || ccall_head_is "C_ARGUMENTS" c ||
                  ccall_reg_eq "events" c in
  let pextra = if is_safe then filter (not o std_pre) pcs else [] in
  let ens' = if pextra = [] then ens else
    list_mk_comb(ens_hd,[step; mk_abs(s0,list_mk_conj(filter std_pre pcs)); post; frame]) in
  let bod' = if kept = [] then ens' else mk_imp(list_mk_conj kept,ens') in
  let orig' = let b = list_mk_forall(vs,bod') in
              match fv with Some f -> mk_exists(f,b) | None -> b in
  let cc0 = ccall_of_arm orig' in
  let cbody0 = if is_safe then snd(dest_exists cc0) else cc0 in
  let vs0,cb = strip_forall cbody0 in
  let r0,core = if is_imp cb then Some(lhand cb),rand cb else None,cb in
  let hd,cargs = strip_comb core in
  let outs = dest_list(el 4 cargs) in
  let out_addrs = map (fst o dest_pair) outs in
  let code_extra = filter (fun h ->
      ccall_head_is "nonoverlapping" h &&
      (let r1 = lhand h and r2 = rand h in
       let other = if is_code r1 then Some r2 else if is_code r2 then Some r1 else None in
       match other with
         Some r -> not(is_frame r) && not(mem (fst(dest_pair r)) out_addrs)
       | None -> false)) kept in
  let extras = resid_addr @ code_extra in
  if extras = [] && not(vfree_in pcv core) && pextra = [] then
    failwith "_AT translator: not needed (no address side condition)" else
  let spv' = match spv with Some v -> v
             | None -> variant (frees tm) (mk_var("stackpointer",`:int64`)) in
  let name = if is_safe then "C_CALL_ARM_SAFE_AT" else "C_CALL_ARM_AT" in
  let cargs' = if not is_safe then cargs else
    let a,b = chop_list 5 cargs in
    a @ [mk_abs(s0, if pextra = [] then `T` else list_mk_conj pextra)] @ b in
  let core' = list_mk_comb(mk_const(name,[]), cargs' @ [pcv;spv';rav]) in
  let hs = (match r0 with Some r -> conjuncts r | None -> []) @ extras in
  let body = if hs = [] then core' else mk_imp(list_mk_conj hs,core') in
  let res = list_mk_forall(vs0 @ [pcv;spv';rav],body) in
  if is_safe then mk_exists(fst(dest_exists cc0),res) else res;;

(* Plain form first; the _AT form only where the plain form fails.          *)
(* Returns (C_CALL statement, theorem, kind, "plain" | "AT").               *)
let ccall_prove_statement ths tm =
  try let cc = ccall_of_arm tm in
      let th,k = CCALL_EQUIV_ARM ths tm cc in cc,th,k,"plain"
  with Failure m_plain ->
    let cc = try ccall_of_arm_at tm with Failure m_at ->
      if String.length m_at >= 24 && String.sub m_at 0 24 = "_AT translator: not need"
      then failwith m_plain
      else failwith (m_plain^" [_AT form: "^m_at^"]") in
    let th,k = try CCALL_EQUIV_ARM_AT ths tm cc with Failure m_at ->
      failwith (m_plain^" [_AT form: "^m_at^"]") in
    cc,th,k,"AT";;
