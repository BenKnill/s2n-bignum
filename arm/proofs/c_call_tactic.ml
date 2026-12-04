(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Prove ORIGINAL <=> C_CALL form (arm/proofs/c_call.ml) for a statement,     *)
(* from the two statements alone (no correctness theorem is used).          *)
(*                                                                           *)
(*   ccall_of_arm : term -> term                                             *)
(*     untrusted translator: original SUBROUTINE_CORRECT/SAFE statement to   *)
(*     the C_CALL_ARM / C_CALL_ARM_SAFE statement.                           *)
(*   CCALL_EQUIV_ARM : thm list -> term -> term -> thm * string              *)
(*     given assumptions (e.g. |- LENGTH mc = 10232) and ORIG, CCALL returns *)
(*     (|- ORIG <=> CCALL, "exact") or (|- ORIG ==> CCALL, "corollary"),     *)
(*     or fails.  Both statements are put into one normal form by proved     *)
(*     conversions and compared up to alpha-equivalence.                     *)
(*   CCALL_RULE_ARM : thm list -> thm -> thm                                 *)
(*     the C_CALL theorem from the original theorem by EQ_MP / MP.           *)
(* ========================================================================= *)

needs "arm/proofs/c_call.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let CCALL_NONOVERLAPPING_SYM = prove
 (`!(a:int64) m b n. nonoverlapping (a,m) (b,n) <=> nonoverlapping (b,n) (a,m)`,
  REWRITE_TAC[nonoverlapping] THEN MESON_TAC[NONOVERLAPPING_MODULO_SYM]);;

let CCALL_NONOVERLAPPING_0 = prove
 (`!(a:int64) b n. (nonoverlapping (a,0) (b,n) <=> T) /\
                   (nonoverlapping (b,n) (a,0) <=> T)`,
  REWRITE_TAC[NONOVERLAPPING; LT]);;

let CCALL_ASSIGNS_BYTES0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = ((=):armstate->armstate->bool)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM; WRITE_COMPONENT_COMPOSE] THEN
  MP_TAC(STRONGLY_VALID_COMPONENT_CONV
   `strongly_valid_component (memory:(armstate,int64->byte)component)`) THEN
  REWRITE_TAC[STRONGLY_VALID_COMPONENT_UNWAP; read_over_write;
              write_over_read; write_over_write] THEN
  SIMP_TAC[bytes]);;

let CCALL_MAYCHANGE_BYTES0 = prove
 (`!(a:int64) l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) =
                 (MAYCHANGE l:armstate->armstate->bool)`,
  REWRITE_TAC[MAYCHANGE; CCALL_ASSIGNS_BYTES0; SEQ_ID]);;

let CCALL_MAYCHANGE_NIL = prove
 (`!R:A->A->bool. R ,, MAYCHANGE [] = R`,
  REWRITE_TAC[MAYCHANGE; SEQ_ID]);;

let CCALL_ENSURES_FORALL_PRE = prove
 (`!step (P:V->S->bool) Q C.
        (!v. ensures step (\s. P v s) Q C) <=>
        ensures step (\s. ?v. P v s) Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let CCALL_MEMACCESS_SAME = prove
 (`!(e:uarch_event list) rr wr rr' wr'.
      ALL (\r. MEM r rr') rr /\ ALL (\r. MEM r rr) rr' /\
      ALL (\w. MEM w wr') wr /\ ALL (\w. MEM w wr) wr'
      ==> (memaccess_inbounds e rr wr <=> memaccess_inbounds e rr' wr')`,
  MESON_TAC[MEMACCESS_INBOUNDS_MEM]);;

let CCALL_DISJ_IDEM = TAUT `(p \/ p) <=> p`;;

(* ------------------------------------------------------------------------- *)
(* Normalizing conversions.  Each is a proved equation; the normal forms of  *)
(* the two statements are compared with aconv.                               *)
(* ------------------------------------------------------------------------- *)

let ccall_numeral_args_conv =
  (* reduce closed numeral arithmetic (e.g. 8 * 6) *)
  DEPTH_CONV NUM_RED_CONV;;

let CCALL_UNFOLD_CONV =
  REWRITE_CONV[C_CALL_ARM; C_CALL_ARM_SAFE; LET_DEF; LET_END_DEF] THENC
  DEPTH_CONV BETA_CONV THENC
  ccall_numeral_args_conv THENC
  REWRITE_CONV[COND_CLAUSES; ALL; APPEND; MAP; NOT_CLAUSES; IMP_CLAUSES] THENC
  DEPTH_CONV GEN_BETA_CONV;;

let CCALL_PRENEX_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV RIGHT_IMP_FORALL_THM ORELSEC REWR_CONV IMP_IMP ORELSEC
    REWR_CONV RIGHT_IMP_EXISTS_THM);;

(* Orientation of nonoverlapping pairs: smaller region (by term order) first *)
let CCALL_NONOVERLAPPING_ORIENT_CONV tm =
  match tm with
    Comb(Comb(Const("nonoverlapping",_),r1),r2) when compare r2 r1 < 0 ->
      PART_MATCH lhs CCALL_NONOVERLAPPING_SYM tm
  | _ -> failwith "CCALL_NONOVERLAPPING_ORIENT_CONV";;

(* Expand literal MAYCHANGE lists to right-associated ASSIGNS chains and    *)
(* sort runs of memory :> bytes items by insertion with proved swaps.       *)
let CCALL_ASSIGNS_SWAP = prove
 (`!(a:int64) m b n.
     ASSIGNS (memory :> bytes(a,m)) ,, ASSIGNS (memory :> bytes(b,n)) =
     (ASSIGNS (memory :> bytes(b,n)) ,, ASSIGNS (memory :> bytes(a,m))
       :armstate->armstate->bool)`,
  REPEAT GEN_TAC THEN CONV_TAC(LAND_CONV ASSIGNS_SWAP_CONV) THEN REFL_TAC);;

let CCALL_ASSIGNS_SWAP3 = prove
 (`!(a:int64) m b n (R:armstate->armstate->bool).
     ASSIGNS (memory :> bytes(a,m)) ,, (ASSIGNS (memory :> bytes(b,n)) ,, R) =
     ASSIGNS (memory :> bytes(b,n)) ,, (ASSIGNS (memory :> bytes(a,m)) ,, R)`,
  REWRITE_TAC[SEQ_ASSOC; CCALL_ASSIGNS_SWAP]);;

let ccall_is_membytes t =
  can (term_match [] `ASSIGNS (memory :> bytes(a:int64,n))`) t;;

let rec CCALL_SEQ_INSERT_CONV tm =
  match tm with
    Comb(Comb(Const(",,",_),x),y) when ccall_is_membytes x ->
      (match y with
         Comb(Comb(Const(",,",_),y1),_) when ccall_is_membytes y1 &&
                                             compare y1 x < 0 ->
           (PART_MATCH lhs CCALL_ASSIGNS_SWAP3 THENC
            RAND_CONV CCALL_SEQ_INSERT_CONV) tm
       | _ when ccall_is_membytes y && compare y x < 0 ->
           PART_MATCH lhs CCALL_ASSIGNS_SWAP tm
       | _ -> REFL tm)
  | _ -> REFL tm;;

let rec CCALL_SEQ_SORT_CONV tm =
  match tm with
    Comb(Comb(Const(",,",_),x),y) ->
      (RAND_CONV CCALL_SEQ_SORT_CONV THENC CCALL_SEQ_INSERT_CONV) tm
  | _ -> REFL tm;;

let CCALL_MAYCHANGE_SORT_CONV =
  GEN_REWRITE_CONV TOP_DEPTH_CONV [MAYCHANGE; SEQ_ID] THENC
  GEN_REWRITE_CONV TOP_DEPTH_CONV [GSYM SEQ_ASSOC] THENC
  ONCE_DEPTH_CONV (fun t -> if is_comb t && is_comb(rator t) &&
                            is_const(rator(rator t)) &&
                            fst(dest_const(rator(rator t))) = ",,"
                         then CCALL_SEQ_SORT_CONV t
                         else failwith "not seq");;

(* Sort and deduplicate the literal lists of memaccess_inbounds *)
let CCALL_MEMACCESS_CONV tm =
  match tm with
    Comb(Comb(Comb(Const("memaccess_inbounds",_),e),rr),wr) ->
      let canon l =
        let items = dest_list l in
        let items' = uniq(sort (fun a b -> compare a b < 0) items) in
        mk_list(items',hd(snd(dest_type(type_of l)))) in
      let rr' = canon rr and wr' = canon wr in
      if rr' = rr && wr' = wr then failwith "CCALL_MEMACCESS_CONV: no change"
      else
        let th = ISPECL [e;rr;wr;rr';wr'] CCALL_MEMACCESS_SAME in
        MP th (EQT_ELIM(REWRITE_CONV[ALL; MEM] (lhand(concl th))))
  | _ -> failwith "CCALL_MEMACCESS_CONV";;

(* Rename the bound state variable of every \x:armstate. body to "s" *)
let CCALL_STATEVAR_CONV =
  let sty = `:armstate` in
  let s = mk_var("s",sty) in
  let conv tm =
    match tm with
      Abs(v,bod) when type_of v = sty && v <> s && not(vfree_in s bod) ->
        ALPHA_CONV s tm
    | _ -> failwith "CCALL_STATEVAR_CONV" in
  TOP_DEPTH_CONV conv;;

(* Canonical conjunctions: flatten, deduplicate, sort *)
let CCALL_CONJ_CANON_CONV tm =
  if not(is_conj tm) then failwith "CCALL_CONJ_CANON_CONV" else
  let cs = conjuncts tm in
  let cs' = uniq(sort (fun a b -> compare a b < 0)
                  (filter (fun c -> c <> `T`) cs)) in
  let tm' = if cs' = [] then `T` else list_mk_conj cs' in
  if tm' = tm then failwith "CCALL_CONJ_CANON_CONV: no change"
  else CONJ_ACI_RULE(mk_eq(tm,tm'));;

let rec CCALL_CONJ_DEEP_CONV tm =
  (SUB_CONV CCALL_CONJ_DEEP_CONV THENC TRY_CONV CCALL_CONJ_CANON_CONV) tm;;

(* Basic normalization applied everywhere *)
let CCALL_REGION_SIZE_CONV =
  let rty = `:int64#num` in
  ONCE_DEPTH_CONV (fun t ->
    if is_pair t && type_of t = rty
    then RAND_CONV (CHANGED_CONV NUM_NORMALIZE_CONV) t
    else failwith "not a region");;

let CCALL_BASIC_CONV ths =
  REWRITE_CONV(ths @ [bignum; ALL; ALLPAIRS; PAIRWISE; APPEND; MAP]) THENC
  ccall_numeral_args_conv THENC
  TRY_CONV CCALL_REGION_SIZE_CONV THENC
  REWRITE_CONV[CCALL_NONOVERLAPPING_0; CCALL_MAYCHANGE_BYTES0;
               CCALL_MAYCHANGE_NIL; CCALL_DISJ_IDEM; NOT_CLAUSES;
               IMP_CLAUSES; AND_CLAUSES; COND_CLAUSES] THENC
  DEPTH_CONV CCALL_NONOVERLAPPING_ORIENT_CONV THENC
  CCALL_MAYCHANGE_SORT_CONV THENC
  DEPTH_CONV CCALL_MEMACCESS_CONV THENC
  CCALL_STATEVAR_CONV THENC
  CCALL_CONJ_DEEP_CONV;;

(* Permute the leading universal quantifiers of tm into the order vs'       *)
let CCALL_FORALL_PERM_CONV vs' tm =
  let vs,bod = strip_forall tm in
  if vs = vs' then REFL tm else
  if length vs <> length vs' || not(set_eq vs vs')
  then failwith "CCALL_FORALL_PERM_CONV: variable sets differ" else
  let tm' = list_mk_forall(vs',bod) in
  let th1 = GENL vs' (SPECL vs (ASSUME tm))
  and th2 = GENL vs (SPECL vs' (ASSUME tm')) in
  IMP_ANTISYM_RULE (DISCH tm th1) (DISCH tm' th2);;

let ccall_var_order vs =
  sort (fun v w -> let (n1,t1) = dest_var v and (n2,t2) = dest_var w in
                   n1 < n2 || (n1 = n2 && string_of_type t1 < string_of_type t2)) vs;;

(* Push universally quantified variables that occur only in the           *)
(* precondition into it as existentials, then unwind equations.           *)
let ccall_head_is name t =
  let h = fst(strip_comb t) in is_const h && fst(dest_const h) = name;;

let CCALL_PUSH1_CONV t =
  (* t = !v. ensures st (\s. b) Q C  -->  ensures st (\s. ?v. b) Q C *)
  let v,ens = dest_forall t in
  let [st;pr;po;fr] = snd(strip_comb ens) in
  let s,b = dest_abs pr in
  let th = ISPECL [st;mk_abs(v,mk_abs(s,b));po;fr] CCALL_ENSURES_FORALL_PRE in
  let th' = CONV_RULE(DEPTH_CONV BETA_CONV) th in
  TRANS (ALPHA t (lhs(concl th'))) th';;

let CCALL_EXISTS_UNWIND_CONV tm =
  let v,b = dest_exists tm in
  let cs = conjuncts b in
  let is_def c = is_eq c &&
    ((rand c = v && not(vfree_in v (lhand c))) ||
     (lhand c = v && not(vfree_in v (rand c)))) in
  let d = find is_def cs in
  let rest = filter (fun c -> c <> d) cs in
  let t = if rand d = v then lhand d else rand d in
  let target = if rest = [] then `T` else vsubst [t,v] (list_mk_conj rest) in
  let th1 = if rest = [] then REFL b
            else CONJ_ACI_RULE(mk_eq(b,mk_conj(d,list_mk_conj rest))) in
  let th2 = BINDER_CONV (K th1) tm in
  let th3 = if rest = [] then
              EQT_INTRO(EXISTS(rand(concl th2),t)(if rand d = v then REFL t else REFL t))
            else
              let r = rand(concl th2) in
              (if rand d = v
               then (REWR_CONV UNWIND_THM1 THENC TRY_CONV BETA_CONV)
               else (REWR_CONV UNWIND_THM2 THENC TRY_CONV BETA_CONV)) r in
  let th = TRANS th2 th3 in
  if aconv (rand(concl th)) target then th
  else failwith "CCALL_EXISTS_UNWIND_CONV";;

let CCALL_PUSH_PRE_CONV tm =
  let vs,bod = strip_forall tm in
  let hyp,ens = if is_imp bod then dest_imp bod else `T`,bod in
  let ens_hd,ens_args = strip_comb ens in
  if not(is_const ens_hd) || fst(dest_const ens_hd) <> "ensures" then
    failwith "CCALL_PUSH_PRE_CONV: not ensures" else
  let [step;pre;post;frame] = ens_args in
  let movers = filter (fun v -> vfree_in v pre && not(vfree_in v hyp) &&
                 not(vfree_in v step) && not(vfree_in v post) &&
                 not(vfree_in v frame)) vs in
  if movers = [] then REFL tm else
  let stay = subtract vs movers in
  let n = length movers in
  let rec pull k t =
    if k = 0 then REFL t
    else (BINDER_CONV (pull (k-1)) THENC
          REWR_CONV (GSYM RIGHT_IMP_FORALL_THM)) t in
  let rec push k t =
    if k = 0 then REFL t
    else (BINDER_CONV (push (k-1)) THENC CCALL_PUSH1_CONV) t in
  let inner = if is_imp bod then pull n THENC RAND_CONV (push n) else push n in
  let unwind_pre = REPEATC(CHANGED_CONV(ONCE_DEPTH_CONV CCALL_EXISTS_UNWIND_CONV)) in
  let unwind = ONCE_DEPTH_CONV (fun t ->
    if ccall_head_is "ensures" t
    then RATOR_CONV(RATOR_CONV(RAND_CONV unwind_pre)) t
    else failwith "not ensures") in
  (CCALL_FORALL_PERM_CONV (stay @ movers) THENC
   funpow (length stay) BINDER_CONV inner THENC
   unwind THENC
   CCALL_CONJ_DEEP_CONV) tm;;

let CCALL_NORM_BODY_CONV ths tm =
  (CCALL_BASIC_CONV ths THENC CCALL_PRENEX_CONV THENC
   CCALL_BASIC_CONV [] THENC
   CCALL_PUSH_PRE_CONV THENC
   (fun t -> CCALL_FORALL_PERM_CONV (ccall_var_order(fst(strip_forall t))) t))
  tm;;

(* Full normal form; for SAFE statements the leading ?f is kept outside.   *)
let CCALL_NORM_CONV ths tm =
  (CCALL_UNFOLD_CONV THENC CCALL_PRENEX_CONV THENC
   TRY_CONV SKOLEM_CONV THENC
   (fun t -> if is_exists t then BINDER_CONV (CCALL_NORM_BODY_CONV ths) t
             else CCALL_NORM_BODY_CONV ths t)) tm;;

(* ------------------------------------------------------------------------- *)
(* Exact / corollary decision.                                               *)
(* ------------------------------------------------------------------------- *)

let ccall_diff n1 n2 =
  (* a short human-readable reason why two normal forms differ *)
  let s t = string_of_term t in
  try
    let strip t = let t = if is_exists t then snd(dest_exists t) else t in
                  let vs,b = strip_forall t in
                  let h,e = if is_imp b then dest_imp b else `T`,b in
                  vs,h,e in
    let v1,h1,e1 = strip n1 and v2,h2,e2 = strip n2 in
    let c1 = conjuncts h1 and c2 = conjuncts h2 in
    let m1 = filter (fun c -> not(exists (aconv c) c2)) c1
    and m2 = filter (fun c -> not(exists (aconv c) c1)) c2 in
    if m1 <> [] || m2 <> [] then
      "hypotheses differ: orig-only ["^String.concat "; " (map s m1)^
      "] ccall-only ["^String.concat "; " (map s m2)^"]"
    else
    let [_;p1;q1;f1] = snd(strip_comb e1) and [_;p2;q2;f2] = snd(strip_comb e2) in
    if not(aconv f1 f2) then "frames differ: orig "^s f1^" ccall "^s f2 else
    if not(set_eq v1 v2) then
      "quantified variables differ: orig-only {"^
      String.concat "," (map (fst o dest_var) (subtract v1 v2))^"} ccall-only {"^
      String.concat "," (map (fst o dest_var) (subtract v2 v1))^"}"
    else
    if not(aconv p1 p2) then "preconditions differ" else
    if not(aconv q1 q2) then "postconditions differ" else
    "normal forms differ"
  with _ -> "normal forms differ (unparsed)";;

(* Corollary for universal statements: same quantifiers and ensures,       *)
(* original hypotheses a subset of the C_CALL hypotheses.                  *)
let CCALL_COROLLARY n1 n2 =
  let vs1,b1 = strip_forall n1 and vs2,b2 = strip_forall n2 in
  if vs1 <> vs2 then failwith "CCALL_COROLLARY: quantifiers" else
  let h1,e1 = if is_imp b1 then dest_imp b1 else `T`,b1
  and h2,e2 = if is_imp b2 then dest_imp b2 else `T`,b2 in
  if not(aconv e1 e2) then failwith "CCALL_COROLLARY: ensures differ" else
  let c1 = conjuncts h1 and c2 = conjuncts h2 in
  if not(forall (fun c -> c = `T` || exists (aconv c) c2) c1)
  then failwith "CCALL_COROLLARY: hypotheses not a subset" else
  let hyps2 = if h2 = `T` then [] else CONJUNCTS(ASSUME h2) in
  let get c = if c = `T` then TRUTH else
    let th = find (fun th -> aconv (concl th) c) hyps2 in
    EQ_MP (ALPHA (concl th) c) th in
  let th_h1 = if h1 = `T` then TRUTH else
    let th = end_itlist CONJ (map get c1) in
    EQ_MP (ALPHA (concl th) h1) th in
  let asm = SPECL vs1 (ASSUME n1) in
  let e_th = if is_imp b1 then MP asm th_h1 else asm in
  let e_th2 = EQ_MP (ALPHA e1 e2) e_th in
  let body = if is_imp b2 then DISCH h2 e_th2 else e_th2 in
  DISCH n1 (EQ_MP (ALPHA (list_mk_forall(vs2,concl body)) n2) (GENL vs2 body));;

(* SAFE: ?f. B1 f  vs  ?G. B2 G.  Witnesses built from the two statements.  *)
let CCALL_SAFE_DIRECTIONS n1 n2 =
  let f,b1 = dest_exists n1 and g,b2 = dest_exists n2 in
  let app_of h b =
    find_term (fun t -> is_comb t &&
                 let hd,args = strip_comb t in hd = h &&
                 length args = length(fst(splitlist dest_fun_ty (type_of h))))
              b in
  let fa = app_of f b1 and ga = app_of g b2 in
  let fargs = snd(strip_comb fa) and gargs = snd(strip_comb ga) in
  let lty = `:(int64#num)list` in
  let frl_actual = find (fun t -> type_of t = lty) (rev gargs) in
  let frame_base = try Some(fst(dest_pair(hd(dest_list frl_actual))))
                   with Failure _ -> None in
  let recanon = DEPTH_CONV BETA_CONV THENC REWRITE_CONV[HD; FST] THENC
                CCALL_CONJ_DEEP_CONV in
  let fwd () =
    (* G := \gparams. f fargs' *)
    let gparams = map (fun t -> if is_var t then t
                         else genvar(type_of t)) gargs in
    let frl = el (index frl_actual gargs) gparams in
    let fargs' = map (fun a ->
        if mem a gparams then a
        else if Some a = frame_base then mk_comb(`FST:int64#num->int64`,
                  mk_comb(mk_const("HD",[`:int64#num`,aty]),frl))
        else failwith "fwd: argument not available") fargs in
    let w = list_mk_abs(gparams,list_mk_comb(f,fargs')) in
    let b2w = vsubst [w,g] b2 in
    let th = recanon b2w in
    if not(aconv (rand(concl th)) b1) then
      failwith ("fwd: "^ccall_diff (rand(concl th)) b1) else
    let th1 = EQ_MP (SYM(TRANS th (ALPHA (rand(concl th)) b1))) (ASSUME b1) in
    let th2 = EXISTS (n2,w) th1 in
    DISCH n1 (CHOOSE (f,ASSUME n1) th2) in
  let bwd () =
    let fparams = map (fun t -> if is_var t then t
                         else genvar(type_of t)) fargs in
    let fr = try Some(el (index (match frame_base with Some b -> b
                                 | None -> failwith "") fargs) fparams)
             with Failure _ -> None in
    let gargs' = map (fun a ->
        if mem a fparams then a
        else if a = frl_actual then
          (match dest_list a with
             [] -> a
           | [p] -> (match fr with
                       Some v -> mk_pair(v,snd(dest_pair p))
                     | None -> failwith "bwd: frame not passed")
                    |> fun x -> mk_list([x],`:int64#num`)
           | _ -> failwith "bwd: frame list")
        else failwith "bwd: argument not passed to f_events") gargs in
    let w = list_mk_abs(fparams,list_mk_comb(g,gargs')) in
    let b1w = vsubst [w,f] b1 in
    let th = recanon b1w in
    if not(aconv (rand(concl th)) b2) then
      failwith ("bwd: "^ccall_diff (rand(concl th)) b2) else
    let th1 = EQ_MP (SYM(TRANS th (ALPHA (rand(concl th)) b2))) (ASSUME b2) in
    let th2 = EXISTS (n1,w) th1 in
    DISCH n2 (CHOOSE (g,ASSUME n2) th2) in
  (try Some(fwd()),"" with Failure m -> None,m),
  (try Some(bwd()),"" with Failure m -> None,m);;

(* A lighter normal form (no pushing into preconditions) for reasons only *)
let CCALL_LITE_CONV ths tm =
  let body t = (CCALL_BASIC_CONV ths THENC CCALL_PRENEX_CONV THENC
                CCALL_BASIC_CONV [] THENC
                (fun t -> CCALL_FORALL_PERM_CONV
                            (ccall_var_order(fst(strip_forall t))) t)) t in
  (CCALL_UNFOLD_CONV THENC CCALL_PRENEX_CONV THENC TRY_CONV SKOLEM_CONV THENC
   (fun t -> if is_exists t then BINDER_CONV body t else body t)) tm;;

let ccall_reason ths orig cc =
  try let l1 = rand(concl(CCALL_NORM_CONV ths orig))
      and l2 = rand(concl(CCALL_NORM_CONV ths cc)) in
      ccall_diff l1 l2
  with Failure m -> "normal forms differ ("^m^")";;

let CCALL_EQUIV_ARM ths orig cc =
  let th1 = CCALL_NORM_CONV ths orig and th2 = CCALL_NORM_CONV ths cc in
  let n1 = rand(concl th1) and n2 = rand(concl th2) in
  if aconv n1 n2 then
    TRANS (TRANS th1 (ALPHA n1 n2)) (SYM th2), "exact"
  else if is_exists n1 && is_exists n2 then
    match CCALL_SAFE_DIRECTIONS n1 n2 with
      (Some f,_), (Some b,_) ->
        let eq = IMP_ANTISYM_RULE f b in
        TRANS (TRANS th1 eq) (SYM th2), "exact"
    | (Some f,_), (None,m) ->
        let imp = IMP_TRANS (IMP_TRANS (fst(EQ_IMP_RULE th1)) f)
                            (snd(EQ_IMP_RULE th2)) in
        imp, "corollary: f_events correspondence only one way ("^m^")"
    | (None,m),_ ->
        let r = ccall_reason ths orig cc in
        failwith ("not covered: "^(if r = "postconditions differ"
                                  then "f_events correspondence: "^m else r))
  else
    let imp = try CCALL_COROLLARY n1 n2 with Failure _ ->
      failwith ("not covered: "^ccall_reason ths orig cc) in
    IMP_TRANS (IMP_TRANS (fst(EQ_IMP_RULE th1)) imp) (snd(EQ_IMP_RULE th2)),
    "corollary: "^ccall_reason ths orig cc;;

(* ------------------------------------------------------------------------- *)
(* Untrusted translator: original statement -> C_CALL statement.            *)
(* Nothing it does is trusted: CCALL_EQUIV_ARM checks the result.           *)
(* ------------------------------------------------------------------------- *)

let ccall_reg_eq name c =
  is_eq c &&
  (match lhand c with
     Comb(Comb(Const("read",_),Const(n,_)),_) -> n = name
   | _ -> false);;


let ccall_of_arm tm =
  let is_safe = is_exists tm in
  let body0 = if is_safe then snd(dest_exists tm) else tm in
  let vs,bod = strip_forall body0 in
  let hyp,ens = if is_imp bod then dest_imp bod else `T`,bod in
  if not(ccall_head_is "ensures" ens) then failwith "translator: not ensures" else
  let [_;pre;post;frame] = snd(strip_comb ens) in
  let s0,preb = dest_abs pre and s1,postb = dest_abs post in
  let pcs = conjuncts preb in
  let abl = try find (ccall_head_is "aligned_bytes_loaded") pcs
            with Failure _ -> failwith "translator: no aligned_bytes_loaded" in
  let [_;wpc;mc] = snd(strip_comb abl) in
  let pcv = rand wpc in
  let spv = try Some(rand(find (ccall_reg_eq "SP") pcs)) with Failure _ -> None in
  let rav = try rand(find (ccall_reg_eq "X30") pcs)
            with Failure _ -> failwith "translator: no X30" in
  let cargs = try find (ccall_head_is "C_ARGUMENTS") pcs
              with Failure _ -> failwith "translator: no C_ARGUMENTS" in
  let args = rand(rator cargs) in
  let ev = if is_safe then
             try Some(rand(find (ccall_reg_eq "events") pcs))
             with Failure _ -> failwith "translator: no events"
           else None in
  let std_pre c = c = abl || ccall_reg_eq "PC" c || ccall_reg_eq "SP" c ||
                  ccall_reg_eq "X30" c || c = cargs ||
                  (is_safe && ccall_reg_eq "events" c) in
  let pconj = filter (not o std_pre) pcs in
  let is_ret c = (ccall_reg_eq "PC" c && rand c = rav) ||
                 (is_disj c && forall (fun d -> ccall_reg_eq "PC" d && rand d = rav)
                                      (disjuncts c)) in
  let qcs = conjuncts postb in
  if not(exists is_ret qcs) then failwith "translator: no return to X30" else
  let qconj = filter (not o is_ret) qcs in
  let mentions_sp t = match spv with Some v -> vfree_in v t | None -> false in
  let region_of_item it =
    (* memory :> bytes(a,n) or memory :> bignum(a,k) *)
    match it with
      Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const("bytes",_),p)) -> p
    | Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const("bignum",_),p)) ->
        let a,k = dest_pair p in mk_pair(a,mk_binop `( * ):num->num->num` `8` k)
    | _ -> failwith ("translator: unexpected frame item "^string_of_term it) in
  let hyps =
    let hyp' = rand(concl(REWRITE_CONV[ALLPAIRS; PAIRWISE; ALL; AND_CLAUSES] hyp)) in
    let hs = if hyp' = `T` then [] else conjuncts hyp' in
    let expand h =
      if ccall_head_is "ALL" h && ccall_head_is "nonoverlapping" (rand(rator h)) &&
         can dest_list (rand h)
      then map (fun x -> mk_comb(rand(rator h),x)) (dest_list(rand h))
      else [h] in
    flat(map expand hs) in
  let hyp_regions =
    itlist (fun h acc -> if ccall_head_is "nonoverlapping" h
                         then [lhand h; rand h] @ acc else acc) hyps [] in
  let pretty r =
    (* prefer the form of a region with the same address used in hypotheses *)
    let a = fst(dest_pair r) in
    try find (fun r' -> fst(dest_pair r') = a) hyp_regions with Failure _ -> r in
  let is_code r = (try fst(dest_pair r) = wpc with Failure _ -> false) in
  let is_frame r = (try mentions_sp (fst(dest_pair r)) with Failure _ -> false) in
  let same_addr r1 r2 = fst(dest_pair r1) = fst(dest_pair r2) in
  let stack, outputs, inputs, framed =
    if not is_safe then
      let rec seqs t = match t with
          Comb(Comb(Const(",,",_),a),b) -> a :: seqs b
        | _ -> [t] in
      let parts = seqs frame in
      let bad () = failwith ("translator: frame is not ABI ,, MAYCHANGE [memory ..]: "^
                             string_of_term frame) in
      if hd parts <> `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI` then bad() else
      let items = flat(map (fun p -> if ccall_head_is "MAYCHANGE" p &&
                                      can dest_list (rand p)
                                   then dest_list(rand p) else bad()) (tl parts)) in
      let regs = map region_of_item items in
      let fr = filter is_frame regs and outs = filter (not o is_frame) regs in
      let stack = match fr with [] -> `0` | [r] -> snd(dest_pair r)
                  | _ -> failwith "translator: two frame regions" in
      let outs = map pretty outs in
      let framed_with = mapfilter (fun h ->
          if ccall_head_is "nonoverlapping" h then
            if is_frame(lhand h) then rand h
            else if is_frame(rand h) then lhand h else fail()
          else fail()) hyps in
      let ins = filter (fun r -> not(is_code r) && not(is_frame r) &&
                         not(exists (same_addr r) outs))
                  (if fr = [] then [] else
                   itlist (fun r acc -> if mem r acc then acc else r::acc)
                          (rev framed_with) [] |> rev) in
      stack, outs, ins, true
    else
      let ma = try find_term (ccall_head_is "memaccess_inbounds") postb
               with Failure _ -> failwith "translator: no memaccess_inbounds" in
      let [_;rr;wr] = snd(strip_comb ma) in
      let rr = dest_list rr and wr = dest_list wr in
      let fr = filter is_frame wr in
      let stack = match fr with [] -> `0` | [r] -> snd(dest_pair r)
                  | _ -> failwith "translator: two frame regions" in
      let outs = filter (not o is_frame) wr in
      let ins = filter (fun r -> not(is_frame r) && not(mem r outs)) rr in
      let framed = not(is_abs frame) in
      stack, outs, ins, framed in
  let ghost_bad t = vfree_in pcv t || mentions_sp t || vfree_in rav t in
  let std_hyp h =
    (match spv with Some v -> h = mk_comb(`(aligned 16):int64->bool`,v) | None -> false) ||
    (ccall_head_is "nonoverlapping" h &&
     (is_code(lhand h) || is_code(rand h) || is_frame(lhand h) || is_frame(rand h))) in
  let resid = filter (not o std_hyp) hyps in
  if exists ghost_bad resid then
    failwith ("translator: residual hypothesis mentions pc/sp/returnaddress: "^
              string_of_term(find ghost_bad resid)) else
  let s = mk_var("s",`:armstate`) in
  let mkpred cs sv = mk_abs(s, if cs = [] then `T` else vsubst [s,sv] (list_mk_conj cs)) in
  let P = mkpred pconj s0 and Q = mkpred qconj s1 in
  if not is_safe && exists ghost_bad [P;Q] then
    let which = if ghost_bad P then "precondition" else "postcondition" in
    let what = String.concat "/" (mapfilter (fun (v,n) ->
                 if exists (vfree_in v) [P;Q] then n else fail())
                 ([pcv,"pc"; rav,"returnaddress"] @
                  (match spv with Some v -> [v,"stackpointer"] | None -> []))) in
    failwith ("translator: "^which^" mentions "^what^
              " (C_CALL_ARM's P and Q cannot see them)") else
  let rlist l = mk_list(l,`:int64#num`) in
  let drop = pcv :: rav :: (match spv with Some v -> [v] | None -> []) @
             (match ev with Some v -> [v] | None -> []) in
  let vs' = filter (fun v -> not(mem v drop)) vs in
  let core =
    if not is_safe then
      (if pconj <> [] || true then ();
       list_mk_comb(mk_const("C_CALL_ARM",[]),
                    [mc;stack;args;rlist inputs;rlist outputs;P;Q]))
    else
      (if pconj <> [] then failwith "translator: SAFE precondition has extra conjuncts";
       if exists (fun c -> not(is_exists c)) qconj || length qconj <> 1
       then failwith "translator: SAFE postcondition shape";
       let fev = fst(dest_exists tm) in
       let fapp = try find_term (fun t -> fst(strip_comb t) = fev &&
                                   length(snd(strip_comb t)) =
                                   length(fst(splitlist dest_fun_ty (type_of fev))))
                                postb
                  with Failure _ -> failwith "translator: no f_events application" in
       let fargs = snd(strip_comb fapp) in
       let n = length fargs in
       let nfix = if stack = `0` then 2 else 3 in
       if n < nfix then failwith "translator: f_events arity" else
       let pub,fixed = chop_list (n - nfix) fargs in
       if hd fixed <> pcv || last fixed <> rav ||
          (nfix = 3 && not(mentions_sp(el 1 fixed)))
       then failwith "translator: f_events arguments are not ... pc [frame] returnaddress" else
       let fty = itlist (fun a ty -> mk_fun_ty (type_of a) ty) pub
                  `:num->(int64#num)list->int64->uarch_event list` in
       let fev' = mk_var(fst(dest_var fev),fty) in
       list_mk_comb(mk_const("C_CALL_ARM_SAFE",[]),
                    [mc;stack;args;rlist inputs;rlist outputs;
                     (if framed then `T` else `F`);
                     list_mk_comb(fev',pub)])) in
  let core = if resid = [] then core else mk_imp(list_mk_conj resid,core) in
  let res = list_mk_forall(vs',core) in
  if is_safe then
    let fev' = find (fun v -> fst(dest_var v) = fst(dest_var(fst(dest_exists tm))))
                    (frees res) in
    mk_exists(fev',res)
  else res;;

(* The code-length side condition for statements that write it as a literal *)
let ccall_length_hyps tm =
  let body0 = if is_exists tm then snd(dest_exists tm) else tm in
  let vs,bod = strip_forall body0 in
  let ens = if is_imp bod then rand bod else bod in
  let pre = el 1 (snd(strip_comb ens)) in
  let abl = find (ccall_head_is "aligned_bytes_loaded") (conjuncts(body pre)) in
  let [_;wpc;mc] = snd(strip_comb abl) in
  let lens = mapfilter (fun t -> let a,n = dest_pair t in
                          if a = wpc && is_numeral n then n else fail())
               (find_terms (fun t -> is_pair t) bod) in
  match uniq(sort (<) lens) with
    [] -> []
  | [n] -> [mk_eq(mk_comb(`LENGTH:byte list->num`,mc),n)]
  | _ -> failwith "two different literal code lengths";;

(* The C_CALL theorem from the original theorem *)
let CCALL_RULE_ARM ths th =
  let cc = ccall_of_arm (concl th) in
  let eq,kind = CCALL_EQUIV_ARM ths (concl th) cc in
  let eq = itlist (fun h e -> PROVE_HYP h e) ths eq in
  if is_eq(concl eq) then EQ_MP eq th else MP eq th;;
