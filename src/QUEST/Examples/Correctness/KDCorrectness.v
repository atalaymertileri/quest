(** * Functional Correctness Proof for Key Distribution (Parameterized over [Q : QOW])
    ====================================================================================

    Proves [KeyDistributionSpec.KeyDistribution_correct_spec] for any module
    [Q : QOW] satisfying the axiomatic [multistep] specification in [QOWSpec]:
      - All 4 SWAP tests ([KeyDistribution.QS]) between identical pure copies of
        [Q.qow_state k0] or [Q.qow_state k1] deterministically measure [false].
      - [Verif] sends [KeyDistribution.l_ok] to [Env] and never sends
        [KeyDistribution.l_abort].
      - All [N] pre-existing spectator qubits remain untouched at their original
        owners and wire indices [0 .. N - 1], and the 8 freshly prepared key
        qubits occupy wires [N .. N + 7] in the product state
        [starting_qstate ⊗ |Q.qow_state k0>^⊗4 ⊗ |Q.qow_state k1>^⊗4] up to
        wire permutation of [N .. N + 7] and global phase.
*)

From SQIR Require Import SQIR UnitaryOps.
Require Import Reals Nat Bool List Lia Permutation.
Require Import Coq.Logic.Classical_Prop.
Require Import Automation FMap header Primitives Process Typechecking ListUtils.
Require Import ExamplesHelpers QOWSpec.
Require Import StateSpecHelpers CorrectnessSpecs.
Require Import BasisSemantics StepSemantics.
Require KeyDistribution.

Local Open Scope nat_scope.

Module KeyDistributionCorrectness (Q : QOW).

  Module S := KeyDistributionSpec Q.
  Module KD := S.KD.
  Module K := KeyDistribution.

  (** ** 1. Closed-Process Substitution Invariance (for opaque [Q.qow]) *)

  Lemma updn_none_ge : forall (l : list (option sort)) k m,
    nth k l None = None ->
    nth k (updn l m None) None = None.
  Proof.
    induction l as [|h t IH]; intros k m H; simpl.
    - destruct k; reflexivity.
    - destruct m as [|m']; simpl.
      + destruct k as [|k']; [reflexivity | exact H].
      + destruct k as [|k']; [exact H | exact (IH k' m' H)].
  Qed.

  Lemma typecheck_expression_subst_noop :
    forall ctx e B d v,
      typecheck_expression ctx e B ->
      (forall k, d <= k -> nth k ctx.1.2 None = None) ->
      subst_expression d d (Val v) e = e.
  Proof.
    intros ctx e B d v Htc Hbd.
    induction Htc; simpl; try reflexivity.
    - unfold in_variable_context in H.
      destruct (Nat.lt_ge_cases x d) as [Hlt | Hge].
      + assert (E : x <? d = true) by (apply Nat.ltb_lt; exact Hlt).
        rewrite E; reflexivity.
      + exfalso; pose proof (Hbd x Hge) as Hn; congruence.
    - rewrite IHHtc1, IHHtc2; auto.
    - rewrite IHHtc1, IHHtc2; auto.
    - rewrite IHHtc1, IHHtc2; auto.
    - rewrite IHHtc1, IHHtc2; auto.
    - rewrite IHHtc1, IHHtc2; auto.
    - rewrite IHHtc1, IHHtc2; auto.
    - rewrite IHHtc; auto.
  Qed.

  Lemma subst_noop_insert_var : forall ctx s d,
    (forall k, d <= k -> nth k ctx.1.2 None = None) ->
    forall k, S d <= k -> nth k (insert_into_variable_context ctx s).1.2 None = None.
  Proof.
    intros ctx s d Hbd [|k'] Hk; [lia|].
    unfold insert_into_variable_context; simpl.
    apply Hbd; lia.
  Qed.

  Lemma subst_noop_remove_var : forall ctx m d,
    (forall k, d <= k -> nth k ctx.1.2 None = None) ->
    forall k, d <= k -> nth k (remove_from_variable_context ctx m).1.2 None = None.
  Proof.
    intros ctx m d Hbd k Hk.
    unfold remove_from_variable_context; simpl.
    apply updn_none_ge; exact (Hbd k Hk).
  Qed.

  Lemma map_subst_expr_noop_forall : forall ctx lz d v,
    (forall e, In e lz -> typecheck_expression ctx e Qubit) ->
    (forall k, d <= k -> nth k ctx.1.2 None = None) ->
    map (subst_expression d d (Val v)) lz = lz.
  Proof.
    intros ctx lz d v Htc Hbd.
    induction lz as [|e tl IH]; simpl; [reflexivity|].
    f_equal.
    - exact (typecheck_expression_subst_noop ctx e Qubit d v (Htc e (or_introl eq_refl)) Hbd).
    - apply IH; intros e' He'; exact (Htc e' (or_intror He')).
  Qed.

  Lemma typecheck_process_subst_noop :
    forall ctx P T,
      typecheck_process ctx P T ->
      forall d v,
        (forall k, d <= k -> nth k ctx.1.2 None = None) ->
        subst_expression_in_process d d (Val v) P = P.
  Proof.
    intros ctx P T Htc.
    refine (typecheck_process_deep_ind
      (fun ctx0 P0 T0 => forall d v,
        (forall k, d <= k -> nth k ctx0.1.2 None = None) ->
        subst_expression_in_process d d (Val v) P0 = P0)
      _ _ _ _ _ _ _ _ _ _ ctx P T Htc).
    - intros ctx0 P0 T0 Hbody IH d v Hbd; simpl; f_equal.
      apply IH; exact (subst_noop_insert_var ctx0 Qubit d Hbd).
    - intros ctx0 z P0 T0 Hz Hbody IH d v Hbd; simpl; f_equal.
      + exact (typecheck_expression_subst_noop ctx0 z Qubit d v Hz Hbd).
      + apply IH; apply subst_noop_insert_var.
        unfold remove_measured_expression_from_context.
        destruct z as [v0|x|]; [destruct v0; exact Hbd | exact (subst_noop_remove_var ctx0 x d Hbd) | exact Hbd].
    - intros ctx0 n U lz P0 T0 Hlen Hfa Hnd Hbody IH d v Hbd; simpl; f_equal.
      + clear Hlen Hnd; induction Hfa as [|e tl He Htl IHl]; simpl; [reflexivity|].
        f_equal; [exact (typecheck_expression_subst_noop ctx0 e Qubit d v He Hbd) | exact IHl].
      + exact (IH d v Hbd).
    - intros ctx0 lz Hiff Hnd d v Hbd; simpl; f_equal.
      exact (map_subst_expr_noop_forall ctx0 lz d v (fun e He => proj1 (Hiff e) He) Hbd).
    - intros ctx0 p e P0 l B T0 He Hbody IH d v Hbd; simpl; f_equal.
      + exact (typecheck_expression_subst_noop ctx0 e B d v He Hbd).
      + apply IH; destruct B; try exact Hbd.
        destruct e as [v0|x|]; [destruct v0; exact Hbd | exact (subst_noop_remove_var ctx0 x d Hbd) | exact Hbd].
    - intros ctx0 p lP lBT Htc_s IH_s d v Hbd; simpl; f_equal.
      clear Htc_s; induction IH_s as [P0 BT HP | P0 BT lP0 lBT0 HP Htl IHl | lP0 lBT0 Htl IHl]; simpl.
      + f_equal; apply HP; exact (subst_noop_insert_var ctx0 BT.1 d Hbd).
      + f_equal; [f_equal; apply HP; exact (subst_noop_insert_var ctx0 BT.1 d Hbd) | exact IHl].
      + f_equal; exact IHl.
    - intros ctx0 e P1 P0 T0 He H1 IH1 H0 IH0 d v Hbd; simpl; f_equal.
      + exact (typecheck_expression_subst_noop ctx0 e header.Bool d v He Hbd).
      + exact (IH1 d v Hbd).
      + exact (IH0 d v Hbd).
    - intros ctx0 P0 T0 Hbody IH Hoq d v Hbd; simpl; f_equal.
      exact (IH d v Hbd).
    - intros ctx0 qc X lz T0 Hpc Hoq Heq Hiff Hnd d v Hbd; simpl; f_equal.
      exact (map_subst_expr_noop_forall ctx0 lz d v (fun e He => proj1 (Hiff e) He) Hbd).
    - intros ctx0 P0 T0 T' Hbody IH Hsub d v Hbd.
      exact (IH d v Hbd).
  Qed.

  Definition S_key (j : nat) : bool :=
    if j <? 2 then false else if j <? 4 then true else if j <? 6 then false else true.

  Definition S_dst (j : nat) : participant :=
    if j <? 4 then K.Buyer else K.Verif.

  Definition S_tail (k0 k1 : list bool) (j : nat) : process :=
    match j with
    | 0 => KD.P_S k0 k1
    | 1 => Q.qow k0 (K.Buyer .+ K.l_PKey_B02 <. Var 0 .>;
           (Q.qow k1 (K.Buyer .+ K.l_PKey_B11 <. Var 0 .>;
           (Q.qow k1 (K.Buyer .+ K.l_PKey_B12 <. Var 0 .>;
           (Q.qow k0 (K.Verif .+ K.l_PKey_V03 <. Var 0 .>;
           (Q.qow k0 (K.Verif .+ K.l_PKey_V04 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V13 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V14 <. Var 0 .>;
           (p_end nil))))))))))))))
    | 2 => Q.qow k1 (K.Buyer .+ K.l_PKey_B11 <. Var 0 .>;
           (Q.qow k1 (K.Buyer .+ K.l_PKey_B12 <. Var 0 .>;
           (Q.qow k0 (K.Verif .+ K.l_PKey_V03 <. Var 0 .>;
           (Q.qow k0 (K.Verif .+ K.l_PKey_V04 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V13 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V14 <. Var 0 .>;
           (p_end nil))))))))))))
    | 3 => Q.qow k1 (K.Buyer .+ K.l_PKey_B12 <. Var 0 .>;
           (Q.qow k0 (K.Verif .+ K.l_PKey_V03 <. Var 0 .>;
           (Q.qow k0 (K.Verif .+ K.l_PKey_V04 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V13 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V14 <. Var 0 .>;
           (p_end nil))))))))))
    | 4 => Q.qow k0 (K.Verif .+ K.l_PKey_V03 <. Var 0 .>;
           (Q.qow k0 (K.Verif .+ K.l_PKey_V04 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V13 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V14 <. Var 0 .>;
           (p_end nil))))))))
    | 5 => Q.qow k0 (K.Verif .+ K.l_PKey_V04 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V13 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V14 <. Var 0 .>;
           (p_end nil))))))
    | 6 => Q.qow k1 (K.Verif .+ K.l_PKey_V13 <. Var 0 .>;
           (Q.qow k1 (K.Verif .+ K.l_PKey_V14 <. Var 0 .>;
           (p_end nil))))
    | 7 => Q.qow k1 (K.Verif .+ K.l_PKey_V14 <. Var 0 .>;
           (p_end nil))
    | _ => p_end nil
    end.

  Lemma S_tail_step : forall k0 k1 j,
    j < 8 ->
    S_tail k0 k1 j =
      Q.qow (if S_key j then k1 else k0)
        (p_send (S_dst j) 0 (Var 0) (S_tail k0 k1 (S j))).
  Proof.
    intros k0 k1 j Hj.
    do 8 (destruct j as [|j]; [reflexivity|]); lia.
  Qed.

  Lemma S_tail_typecheck : forall k0 k1 j,
    exists T, typecheck_process empty_context (S_tail k0 k1 j) T.
  Proof.
    intros k0 k1 j.
    do 8 (destruct j as [|j];
      [eexists; unfold S_tail, KD.P_S, K.l_PKey_B01, K.l_PKey_B02, K.l_PKey_B11, K.l_PKey_B12,
          K.l_PKey_V03, K.l_PKey_V04, K.l_PKey_V13, K.l_PKey_V14;
       repeat eapply KD.qow_send_typecheck;
       eapply K.p_end_nil_typecheck_qubit_free;
       [repeat apply K.after_qow_send_preserves_no_qubit_vars;
        intros x Hlk; unfold in_variable_context, empty_context in Hlk;
        destruct x; simpl in Hlk; discriminate
       |intros q Hlk; unfold in_qubit_context, empty_context in Hlk;
        simpl in Hlk; discriminate]|]).
    exists tree.ltt_end; simpl; eapply K.p_end_nil_typecheck_qubit_free.
    - intros x Hlk; unfold in_variable_context, empty_context in Hlk; destruct x; simpl in Hlk; discriminate.
    - intros q Hlk; unfold in_qubit_context, empty_context in Hlk; simpl in Hlk; discriminate.
  Qed.

  Lemma S_tail_subst_noop : forall k0 k1 j v,
    subst_expression_in_process 0 0 (Val v) (S_tail k0 k1 j) = S_tail k0 k1 j.
  Proof.
    intros k0 k1 j v.
    destruct (S_tail_typecheck k0 k1 j) as [T Htc].
    exact (typecheck_process_subst_noop empty_context (S_tail k0 k1 j) T Htc 0 v
      (fun k _ => match k with 0 => eq_refl | S _ => eq_refl end)).
  Qed.

  (** ** 2. 3-Qubit [QS] SWAP-Test Gate Algebra *)

  Inductive qs_gate :=
  | QG_Ha | QG_Hc
  | QG_Ta | QG_Tb | QG_Tc
  | QG_Sb | QG_Sc
  | QG_CNOT_ab | QG_CNOT_ac | QG_CNOT_bc | QG_CNOT_cb.

  Fixpoint run_qs_ops (ops : list qs_gate) (qa qb qc : qubit_reference) (cont : process) : process :=
    match ops with
    | nil => cont
    | op :: tl =>
        let rest := run_qs_ops tl qa qb qc cont in
        match op with
        | QG_Ha => H (Val (QVal qa)) rest
        | QG_Hc => H (Val (QVal qc)) rest
        | QG_Ta => T (Val (QVal qa)) rest
        | QG_Tb => T (Val (QVal qb)) rest
        | QG_Tc => T (Val (QVal qc)) rest
        | QG_Sb => S_ (Val (QVal qb)) rest
        | QG_Sc => S_ (Val (QVal qc)) rest
        | QG_CNOT_ab => CNOT (Val (QVal qa)) (Val (QVal qb)) rest
        | QG_CNOT_ac => CNOT (Val (QVal qa)) (Val (QVal qc)) rest
        | QG_CNOT_bc => CNOT (Val (QVal qb)) (Val (QVal qc)) rest
        | QG_CNOT_cb => CNOT (Val (QVal qc)) (Val (QVal qb)) rest
        end
    end.

  Definition w8 : Complex.C := Cexp (PI / 4)%R.

  Definition eval_qs_gate (op : qs_gate) (f : bool -> bool -> bool -> Complex.C)
      (ba bb bc : bool) : Complex.C :=
    match op with
    | QG_Ha => (inv_sqrt2 * (f false bb bc + (if ba then -Complex.C1 else Complex.C1) * f true bb bc))%C
    | QG_Hc => (inv_sqrt2 * (f ba bb false + (if bc then -Complex.C1 else Complex.C1) * f ba bb true))%C
    | QG_Ta => ((if ba then w8 else Complex.C1) * f ba bb bc)%C
    | QG_Tb => ((if bb then w8 else Complex.C1) * f ba bb bc)%C
    | QG_Tc => ((if bc then w8 else Complex.C1) * f ba bb bc)%C
    | QG_Sb => ((if bb then Ci else Complex.C1) * f ba bb bc)%C
    | QG_Sc => ((if bc then Ci else Complex.C1) * f ba bb bc)%C
    | QG_CNOT_ab => f ba (if ba then negb bb else bb) bc
    | QG_CNOT_ac => f ba bb (if ba then negb bc else bc)
    | QG_CNOT_bc => f ba bb (if bb then negb bc else bc)
    | QG_CNOT_cb => f ba (if bc then negb bb else bb) bc
    end.

  Fixpoint eval_qs_ops (ops : list qs_gate) (f : bool -> bool -> bool -> Complex.C)
      : bool -> bool -> bool -> Complex.C :=
    match ops with
    | nil => f
    | op :: tl => eval_qs_ops tl (eval_qs_gate op f)
    end.

  Lemma eval_qs_ops_app : forall ops1 ops2 f,
    eval_qs_ops (ops1 ++ ops2) f = eval_qs_ops ops2 (eval_qs_ops ops1 f).
  Proof.
    induction ops1 as [|op tl IH]; intros ops2 f; simpl; [reflexivity | apply IH].
  Qed.

  Definition tdag_b : list qs_gate := QG_Tb :: QG_Sb :: QG_Sb :: QG_Sb :: nil.
  Definition tdag_c : list qs_gate := QG_Tc :: QG_Sc :: QG_Sc :: QG_Sc :: nil.

  Definition ccz_ops : list qs_gate :=
    (QG_CNOT_bc :: nil) ++ tdag_c ++
    (QG_CNOT_ac :: QG_Tc :: QG_CNOT_bc :: nil) ++ tdag_c ++
    (QG_CNOT_ac :: QG_CNOT_ab :: nil) ++ tdag_b ++
    (QG_CNOT_ab :: QG_Ta :: QG_Tb :: QG_Tc :: nil).

  Definition toffoli_ops : list qs_gate := (QG_Hc :: nil) ++ ccz_ops ++ (QG_Hc :: nil).
  Definition cswap_ops : list qs_gate := (QG_CNOT_cb :: nil) ++ toffoli_ops ++ (QG_CNOT_cb :: nil).
  Definition qs_all_ops : list qs_gate := (QG_Ha :: nil) ++ cswap_ops ++ (QG_Ha :: nil).

  Lemma w8_inv_eq : (-Ci * w8 * w8 = Complex.C1)%C.
  Proof.
    unfold w8; transitivity (-Ci * (Cexp (PI / 4)%R * Cexp (PI / 4)%R))%C; [lca|].
    rewrite Cexp_PI_4_sq; lca.
  Qed.

  Lemma eval_tdag_b : forall f ba bb bc,
    eval_qs_ops tdag_b f ba bb bc = ((if bb then -Ci * w8 else Complex.C1) * f ba bb bc)%C.
  Proof. intros f ba bb bc; destruct bb; simpl; lca. Qed.

  Lemma eval_tdag_c : forall f ba bb bc,
    eval_qs_ops tdag_c f ba bb bc = ((if bc then -Ci * w8 else Complex.C1) * f ba bb bc)%C.
  Proof. intros f ba bb bc; destruct bc; simpl; lca. Qed.

  Lemma eval_ccz_ops : forall f ba bb bc,
    eval_qs_ops ccz_ops f ba bb bc = ((if ba && bb && bc then -Complex.C1 else Complex.C1) * f ba bb bc)%C.
  Proof.
    intros f ba bb bc.
    unfold ccz_ops; rewrite !eval_qs_ops_app.
    Opaque w8.
    repeat (cbn [eval_qs_ops eval_qs_gate]; try rewrite !eval_tdag_c; try rewrite !eval_tdag_b).
    destruct ba, bb, bc; simpl; try lca.
    - Transparent w8. transitivity (((w8 * w8) * (w8 * w8)) * f true true true)%C; [ring | unfold w8; rewrite Cexp_PI_4_sq; lca].
    - transitivity ((-Ci * w8 * w8) * (-Ci * w8 * w8) * f true true false)%C; [ring | rewrite w8_inv_eq; ring].
    - transitivity ((-Ci * w8 * w8) * (-Ci * w8 * w8) * f true false true)%C; [ring | rewrite w8_inv_eq; ring].
    - transitivity ((-Ci * w8 * w8) * (-Ci * w8 * w8) * f true false false)%C; [ring | rewrite w8_inv_eq; ring].
    - first [ transitivity ((-Ci * w8 * w8) * f false true true)%C; [ring | rewrite w8_inv_eq; ring]
            | transitivity ((-Ci * w8 * w8) * (-Ci * w8 * w8) * f false true true)%C; [ring | rewrite w8_inv_eq; ring] ].
    - first [ transitivity ((-Ci * w8 * w8) * f false true false)%C; [ring | rewrite w8_inv_eq; ring]
            | transitivity ((-Ci * w8 * w8) * (-Ci * w8 * w8) * f false true false)%C; [ring | rewrite w8_inv_eq; ring] ].
    - first [ transitivity ((-Ci * w8 * w8) * f false false true)%C; [ring | rewrite w8_inv_eq; ring]
            | transitivity ((-Ci * w8 * w8) * (-Ci * w8 * w8) * f false false true)%C; [ring | rewrite w8_inv_eq; ring] ].
  Qed.

  Lemma eval_toffoli_ops : forall f ba bb bc,
    eval_qs_ops toffoli_ops f ba bb bc = f ba bb (if ba && bb then negb bc else bc).
  Proof.
    intros f ba bb bc.
    unfold toffoli_ops; rewrite !eval_qs_ops_app; cbn [eval_qs_ops eval_qs_gate].
    rewrite !eval_ccz_ops; cbn [eval_qs_gate].
    destruct ba, bb, bc; simpl;
      match goal with
      | |- _ = ?rhs =>
          transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * rhs)%C;
          [lca | rewrite inv_sqrt2_sq; lca]
      end.
  Qed.

  Lemma eval_cswap_ops : forall f ba bb bc,
    eval_qs_ops cswap_ops f ba bb bc = if ba then f ba bc bb else f ba bb bc.
  Proof.
    intros f ba bb bc.
    unfold cswap_ops; rewrite !eval_qs_ops_app; cbn [eval_qs_ops eval_qs_gate].
    rewrite !eval_toffoli_ops; cbn [eval_qs_gate].
    destruct ba, bb, bc; reflexivity.
  Qed.

  Definition qs_init_fn (psi : state_vector 1) (ba bb bc : bool) : Complex.C :=
    if ba then Complex.C0 else (psi (b2n bb) 0%nat * psi (b2n bc) 0%nat)%C.

  Lemma eval_qs_all_ops : forall (psi : state_vector 1) ba bb bc,
    eval_qs_ops qs_all_ops (qs_init_fn psi) ba bb bc =
      if ba then Complex.C0 else (psi (b2n bb) 0%nat * psi (b2n bc) 0%nat)%C.
  Proof.
    intros psi ba bb bc.
    unfold qs_all_ops; rewrite !eval_qs_ops_app; cbn [eval_qs_ops eval_qs_gate].
    rewrite !eval_cswap_ops; cbn [eval_qs_gate].
    unfold qs_init_fn; destruct ba, bb, bc; simpl;
      try (transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * (psi 0%nat 0%nat * psi 0%nat 0%nat))%C; [lca | rewrite inv_sqrt2_sq; lca]);
      try (transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * (psi 1%nat 0%nat * psi 1%nat 0%nat))%C; [lca | rewrite inv_sqrt2_sq; lca]);
      try (transitivity ((inv_sqrt2 * inv_sqrt2) * (psi 0%nat 0%nat * psi 1%nat 0%nat + psi 1%nat 0%nat * psi 0%nat 0%nat))%C; [lca | rewrite inv_sqrt2_sq; lca]);
      try (transitivity ((inv_sqrt2 * inv_sqrt2) * (psi 1%nat 0%nat * psi 0%nat 0%nat + psi 0%nat 0%nat * psi 1%nat 0%nat))%C; [lca | rewrite inv_sqrt2_sq; lca]);
      lca.
  Qed.

  Lemma subst_env_proc_qs_body :
    forall qa env i1 i2 q1 q2 cont,
      nth_error env i1 = Some (QVal q1) ->
      nth_error env i2 = Some (QVal q2) ->
      subst_env_proc (QVal qa :: env) 0
        (H (Var 0) (CSWAP (Var 0) (Var (S i1)) (Var (S i2)) (H (Var 0) (p_measure (Var 0) cont)))) =
      run_qs_ops qs_all_ops qa q1 q2
        (p_measure (Val (QVal qa)) (subst_env_proc (QVal qa :: env) 1 cont)).
  Proof.
    intros qa env i1 i2 q1 q2 cont H1 H2.
    unfold qs_all_ops, cswap_ops, toffoli_ops, ccz_ops, tdag_b, tdag_c.
    unfold H, CSWAP, Toffoli, Tdag, T, S_, CNOT.
    simpl; rewrite H1, H2; reflexivity.
  Qed.

  Lemma amp_qs_gate_step :
    forall M (v : state_vector M) (op : qs_gate) wa wb wc
           (F : bool -> bool -> bool -> Complex.C)
           (rest : (nat -> bool) -> Complex.C),
      wa < M -> wb < M -> wc < M ->
      wa <> wb -> wa <> wc -> wb <> wc ->
      (forall g b, rest (upd_bit g wa b) = rest g) ->
      (forall g b, rest (upd_bit g wb b) = rest g) ->
      (forall g b, rest (upd_bit g wc b) = rest g) ->
      (forall g, amp M v g = (F (g wa) (g wb) (g wc) * rest g)%C) ->
      forall g,
        amp M (uc_eval (match op with
                        | QG_Ha => @SQIR.H M wa
                        | QG_Hc => @SQIR.H M wc
                        | QG_Ta => @SQIR.T M wa
                        | QG_Tb => @SQIR.T M wb
                        | QG_Tc => @SQIR.T M wc
                        | QG_Sb => @SQIR.P M wb
                        | QG_Sc => @SQIR.P M wc
                        | QG_CNOT_ab => @SQIR.CNOT M wa wb
                        | QG_CNOT_ac => @SQIR.CNOT M wa wc
                        | QG_CNOT_bc => @SQIR.CNOT M wb wc
                        | QG_CNOT_cb => @SQIR.CNOT M wc wb
                        end) × v) g =
          (eval_qs_gate op F (g wa) (g wb) (g wc) * rest g)%C.
  Proof.
    intros M v op wa wb wc F rest Hwa Hwb Hwc Hab Hac Hbc Hra Hrb Hrc Hv g.
    destruct op; simpl.
    - rewrite amp_UH by exact Hwa; rewrite !Hv, !upd_bit_eq, !upd_bit_neq by lia; rewrite !Hra; lca.
    - rewrite amp_UH by exact Hwc; rewrite !Hv, !upd_bit_eq, !upd_bit_neq by lia; rewrite !Hrc; lca.
    - rewrite amp_UT by exact Hwa; rewrite Hv; unfold w8; lca.
    - rewrite amp_UT by exact Hwb; rewrite Hv; unfold w8; lca.
    - rewrite amp_UT by exact Hwc; rewrite Hv; unfold w8; lca.
    - rewrite amp_US by exact Hwb; rewrite Hv; lca.
    - rewrite amp_US by exact Hwc; rewrite Hv; lca.
    - rewrite amp_UCNOT by lia; destruct (g wa) eqn:Ewa; simpl; [rewrite Hv, upd_bit_eq, !upd_bit_neq by lia; rewrite Ewa, Hrb; lca | rewrite Hv, Ewa; lca].
    - rewrite amp_UCNOT by lia; destruct (g wa) eqn:Ewa; simpl; [rewrite Hv, upd_bit_eq, !upd_bit_neq by lia; rewrite Ewa, Hrc; lca | rewrite Hv, Ewa; lca].
    - rewrite amp_UCNOT by lia; destruct (g wb) eqn:Ewb; simpl; [rewrite Hv, upd_bit_eq, !upd_bit_neq by lia; rewrite Ewb, Hrc; lca | rewrite Hv, Ewb; lca].
    - rewrite amp_UCNOT by lia; destruct (g wc) eqn:Ewc; simpl; [rewrite Hv, upd_bit_eq, !upd_bit_neq by lia; rewrite Ewc, Hrb; lca | rewrite Hv, Ewc; lca].
  Qed.

  Lemma run_qs_ops_nonrec : forall ops qa q1 q2 cont,
    (forall R, cont <> p_rec R) ->
    forall R, run_qs_ops ops qa q1 q2 cont <> p_rec R.
  Proof.
    intros [|op tl] qa q1 q2 cont Hc R; simpl; [exact (Hc R)|destruct op; discriminate].
  Qed.

  (** ** 3. Protocol Stages, Slot Map, and Main Invariant *)

  Inductive S_stage :=
  | S_qow (j : nat)
  | S_send (j : nat) (q : qubit_reference)
  | S_done.

  Definition proc_S (k0 k1 : list bool) (st : S_stage) : process :=
    match st with
    | S_qow j => S_tail k0 k1 j
    | S_send j q => p_send (S_dst j) 0 (Val (QVal q)) (S_tail k0 k1 (S j))
    | S_done => p_end nil
    end.

  Definition B_tail_after_qs (idx : nat) : process :=
    match idx with
    | 0 => K.QS (Var 3) (Var 2)
            (IF (Op Or (Var 2 :: Var 0 :: nil))
             THEN (K.Verif .+ K.l_abort <. UNIT .>; (p_end (Var 7 :: Var 6 :: Var 5 :: Var 4 :: nil)))
             ELSE (K.Verif .+ K.l_ok <. Var 7 .>;
                   (K.Verif .+ K.l_ok1 <. Var 5 .>;
                    (K.Verif .& {
                       0 => (p_end (Var 7 :: Var 5 :: nil))
                     | 1 => (K.Verif .& K.l_ok1 .;
                             (K.QS (Var 1) (Var 8)
                               (K.QS (Var 2) (Var 8)
                                 (IF (Op Or (Var 2 :: Var 0 :: nil))
                                  THEN (K.Verif .+ K.l_abort <. UNIT .>; (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil)))
                                  ELSE (K.Verif .+ K.l_ok <. UNIT .>; (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil)))))))
                     }))))
    | 1 => IF (Op Or (Var 2 :: Var 0 :: nil))
           THEN (K.Verif .+ K.l_abort <. UNIT .>; (p_end (Var 7 :: Var 6 :: Var 5 :: Var 4 :: nil)))
           ELSE (K.Verif .+ K.l_ok <. Var 7 .>;
                 (K.Verif .+ K.l_ok1 <. Var 5 .>;
                  (K.Verif .& {
                     0 => (p_end (Var 7 :: Var 5 :: nil))
                   | 1 => (K.Verif .& K.l_ok1 .;
                           (K.QS (Var 1) (Var 8)
                             (K.QS (Var 2) (Var 8)
                               (IF (Op Or (Var 2 :: Var 0 :: nil))
                                THEN (K.Verif .+ K.l_abort <. UNIT .>; (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil)))
                                ELSE (K.Verif .+ K.l_ok <. UNIT .>; (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil)))))))
                   })))
    | 2 => K.QS (Var 2) (Var 8)
             (IF (Op Or (Var 2 :: Var 0 :: nil))
              THEN (K.Verif .+ K.l_abort <. UNIT .>; (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil)))
              ELSE (K.Verif .+ K.l_ok <. UNIT .>; (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil))))
    | _ => IF (Op Or (Var 2 :: Var 0 :: nil))
           THEN (K.Verif .+ K.l_abort <. UNIT .>; (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil)))
           ELSE (K.Verif .+ K.l_ok <. UNIT .>; (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil)))
    end.

  Definition B_qs_vars (idx : nat) : nat * nat :=
    match idx with 0 | 1 => (3, 2) | 2 => (1, 8) | _ => (2, 8) end.

  Definition B_qs_idx_kb (idx : nat) : bool :=
    match idx with 0 | 2 => false | _ => true end.

  Inductive B_stage :=
  | B_recv (j : nat)
  | B_qs_newq (idx : nat)
  | B_qs_run (idx : nat) (qa q1 q2 : qubit_reference) (done rem : list qs_gate)
  | B_qs_meas (idx : nat) (qa q1 q2 : qubit_reference)
  | B_if0 | B_send_k0 | B_send_k1 | B_recv_v0 | B_recv_v1 | B_if1 | B_send_ok | B_done.

  Definition B_recv_tail (j : nat) : process :=
    match j with
    | 0 => K.P_B
    | 1 => K.Seller .& K.l_PKey_B02 .;
           (K.Seller .& K.l_PKey_B11 .;
            (K.Seller .& K.l_PKey_B12 .;
             (K.QS (Var 3) (Var 2) (B_tail_after_qs 0))))
    | 2 => K.Seller .& K.l_PKey_B11 .;
           (K.Seller .& K.l_PKey_B12 .;
            (K.QS (Var 3) (Var 2) (B_tail_after_qs 0)))
    | 3 => K.Seller .& K.l_PKey_B12 .;
           (K.QS (Var 3) (Var 2) (B_tail_after_qs 0))
    | _ => K.QS (Var 3) (Var 2) (B_tail_after_qs 0)
    end.

  Definition B_after_meas (idx : nat) : B_stage :=
    match idx with 0 => B_qs_newq 1 | 1 => B_if0 | 2 => B_qs_newq 3 | _ => B_if1 end.

  Definition proc_B (env : list value) (st : B_stage) : process :=
    match st with
    | B_recv j => subst_env_proc env 0 (B_recv_tail j)
    | B_qs_newq idx =>
        let '(i1, i2) := B_qs_vars idx in
        subst_env_proc env 0 (K.QS (Var i1) (Var i2) (B_tail_after_qs idx))
    | B_qs_run idx qa q1 q2 _ rem =>
        run_qs_ops rem qa q1 q2
          (p_measure (Val (QVal qa)) (subst_env_proc (QVal qa :: env) 1 (B_tail_after_qs idx)))
    | B_qs_meas idx qa _ _ =>
        p_measure (Val (QVal qa)) (subst_env_proc (QVal qa :: env) 1 (B_tail_after_qs idx))
    | B_if0 => subst_env_proc env 0 (B_tail_after_qs 1)
    | B_send_k0 => subst_env_proc env 0
        (K.Verif .+ K.l_ok <. Var 7 .>;
         (K.Verif .+ K.l_ok1 <. Var 5 .>;
          (K.Verif .& { 0 => (p_end (Var 7 :: Var 5 :: nil))
                      | 1 => (K.Verif .& K.l_ok1 .; (K.QS (Var 1) (Var 8) (B_tail_after_qs 2))) })))
    | B_send_k1 => subst_env_proc env 0
        (K.Verif .+ K.l_ok1 <. Var 5 .>;
         (K.Verif .& { 0 => (p_end (Var 7 :: Var 5 :: nil))
                     | 1 => (K.Verif .& K.l_ok1 .; (K.QS (Var 1) (Var 8) (B_tail_after_qs 2))) }))
    | B_recv_v0 => subst_env_proc env 0
        (K.Verif .& { 0 => (p_end (Var 7 :: Var 5 :: nil))
                    | 1 => (K.Verif .& K.l_ok1 .; (K.QS (Var 1) (Var 8) (B_tail_after_qs 2))) })
    | B_recv_v1 => subst_env_proc env 0
        (K.Verif .& K.l_ok1 .; (K.QS (Var 1) (Var 8) (B_tail_after_qs 2)))
    | B_if1 => subst_env_proc env 0 (B_tail_after_qs 3)
    | B_send_ok => subst_env_proc env 0
        (K.Verif .+ K.l_ok <. UNIT .>; (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil)))
    | B_done => subst_env_proc env 0 (p_end (Var 12 :: Var 10 :: Var 5 :: Var 4 :: nil))
    end.

  Definition V_tail_after_qs (idx : nat) : process :=
    match idx with
    | 0 => K.QS (Var 3) (Var 2)
            (K.Buyer .& {
               0 => (Env .+ K.l_abort <. UNIT .>; (p_end (Var 8 :: Var 7 :: Var 6 :: Var 5 :: nil)))
             | 1 => (K.Buyer .& K.l_ok1 .;
                     (IF (Op Or (Var 4 :: Var 2 :: nil))
                      THEN (K.Buyer .+ K.l_abort <. UNIT .>;
                            (Env .+ K.l_abort <. UNIT .>;
                             (p_end (Var 9 :: Var 8 :: Var 7 :: Var 6 :: Var 1 :: Var 0 :: nil))))
                      ELSE (K.Buyer .+ K.l_ok <. Var 9 .>;
                            (K.Buyer .+ K.l_ok1 <. Var 7 .>;
                             (K.Buyer .& {
                                0 => (Env .+ K.l_abort <. UNIT .>; (p_end (Var 9 :: Var 7 :: Var 2 :: Var 1 :: nil)))
                              | 1 => (K.QS (Var 2) (Var 9)
                                       (K.QS (Var 3) (Var 9)
                                         (IF (Op Or (Var 2 :: Var 0 :: nil))
                                          THEN (Env .+ K.l_abort <. UNIT .>; (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil)))
                                          ELSE (Env .+ K.l_ok <. UNIT .>; (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil))))))
                              })))))
             })
    | 1 => K.Buyer .& {
             0 => (Env .+ K.l_abort <. UNIT .>; (p_end (Var 8 :: Var 7 :: Var 6 :: Var 5 :: nil)))
           | 1 => (K.Buyer .& K.l_ok1 .;
                   (IF (Op Or (Var 4 :: Var 2 :: nil))
                    THEN (K.Buyer .+ K.l_abort <. UNIT .>;
                          (Env .+ K.l_abort <. UNIT .>;
                           (p_end (Var 9 :: Var 8 :: Var 7 :: Var 6 :: Var 1 :: Var 0 :: nil))))
                    ELSE (K.Buyer .+ K.l_ok <. Var 9 .>;
                          (K.Buyer .+ K.l_ok1 <. Var 7 .>;
                           (K.Buyer .& {
                              0 => (Env .+ K.l_abort <. UNIT .>; (p_end (Var 9 :: Var 7 :: Var 2 :: Var 1 :: nil)))
                            | 1 => (K.QS (Var 2) (Var 9)
                                     (K.QS (Var 3) (Var 9)
                                       (IF (Op Or (Var 2 :: Var 0 :: nil))
                                        THEN (Env .+ K.l_abort <. UNIT .>; (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil)))
                                        ELSE (Env .+ K.l_ok <. UNIT .>; (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil))))))
                            })))))
           }
    | 2 => K.QS (Var 3) (Var 9)
             (IF (Op Or (Var 2 :: Var 0 :: nil))
              THEN (Env .+ K.l_abort <. UNIT .>; (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil)))
              ELSE (Env .+ K.l_ok <. UNIT .>; (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil))))
    | _ => IF (Op Or (Var 2 :: Var 0 :: nil))
           THEN (Env .+ K.l_abort <. UNIT .>; (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil)))
           ELSE (Env .+ K.l_ok <. UNIT .>; (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil)))
    end.

  Definition V_qs_vars (idx : nat) : nat * nat :=
    match idx with 0 | 1 => (3, 2) | 2 => (2, 9) | _ => (3, 9) end.

  Definition V_qs_idx_kb (idx : nat) : bool :=
    match idx with 0 | 2 => false | _ => true end.

  Inductive V_stage :=
  | V_recv (j : nat)
  | V_qs_newq (idx : nat)
  | V_qs_run (idx : nat) (qa q1 q2 : qubit_reference) (done rem : list qs_gate)
  | V_qs_meas (idx : nat) (qa q1 q2 : qubit_reference)
  | V_recv_b0 | V_recv_b1 | V_if0 | V_send_k0 | V_send_k1 | V_recv_ok | V_if1 | V_send_env | V_done.

  Definition V_recv_tail (j : nat) : process :=
    match j with
    | 0 => K.P_V
    | 1 => K.Seller .& K.l_PKey_V04 .;
           (K.Seller .& K.l_PKey_V13 .;
            (K.Seller .& K.l_PKey_V14 .;
             (K.QS (Var 3) (Var 2) (V_tail_after_qs 0))))
    | 2 => K.Seller .& K.l_PKey_V13 .;
           (K.Seller .& K.l_PKey_V14 .;
            (K.QS (Var 3) (Var 2) (V_tail_after_qs 0)))
    | 3 => K.Seller .& K.l_PKey_V14 .;
           (K.QS (Var 3) (Var 2) (V_tail_after_qs 0))
    | _ => K.QS (Var 3) (Var 2) (V_tail_after_qs 0)
    end.

  Definition V_after_meas (idx : nat) : V_stage :=
    match idx with 0 => V_qs_newq 1 | 1 => V_recv_b0 | 2 => V_qs_newq 3 | _ => V_if1 end.

  Definition proc_V (env : list value) (st : V_stage) : process :=
    match st with
    | V_recv j => subst_env_proc env 0 (V_recv_tail j)
    | V_qs_newq idx =>
        let '(i1, i2) := V_qs_vars idx in
        subst_env_proc env 0 (K.QS (Var i1) (Var i2) (V_tail_after_qs idx))
    | V_qs_run idx qa q1 q2 _ rem =>
        run_qs_ops rem qa q1 q2
          (p_measure (Val (QVal qa)) (subst_env_proc (QVal qa :: env) 1 (V_tail_after_qs idx)))
    | V_qs_meas idx qa _ _ =>
        p_measure (Val (QVal qa)) (subst_env_proc (QVal qa :: env) 1 (V_tail_after_qs idx))
    | V_recv_b0 => subst_env_proc env 0 (V_tail_after_qs 1)
    | V_recv_b1 => subst_env_proc env 0
        (K.Buyer .& K.l_ok1 .;
         (IF (Op Or (Var 4 :: Var 2 :: nil))
          THEN (K.Buyer .+ K.l_abort <. UNIT .>;
                (Env .+ K.l_abort <. UNIT .>;
                 (p_end (Var 9 :: Var 8 :: Var 7 :: Var 6 :: Var 1 :: Var 0 :: nil))))
          ELSE (K.Buyer .+ K.l_ok <. Var 9 .>;
                (K.Buyer .+ K.l_ok1 <. Var 7 .>;
                 (K.Buyer .& { 0 => (Env .+ K.l_abort <. UNIT .>; (p_end (Var 9 :: Var 7 :: Var 2 :: Var 1 :: nil)))
                             | 1 => (K.QS (Var 2) (Var 9) (V_tail_after_qs 2)) })))))
    | V_if0 => subst_env_proc env 0
        (IF (Op Or (Var 4 :: Var 2 :: nil))
         THEN (K.Buyer .+ K.l_abort <. UNIT .>;
               (Env .+ K.l_abort <. UNIT .>;
                (p_end (Var 9 :: Var 8 :: Var 7 :: Var 6 :: Var 1 :: Var 0 :: nil))))
         ELSE (K.Buyer .+ K.l_ok <. Var 9 .>;
               (K.Buyer .+ K.l_ok1 <. Var 7 .>;
                (K.Buyer .& { 0 => (Env .+ K.l_abort <. UNIT .>; (p_end (Var 9 :: Var 7 :: Var 2 :: Var 1 :: nil)))
                            | 1 => (K.QS (Var 2) (Var 9) (V_tail_after_qs 2)) }))))
    | V_send_k0 => subst_env_proc env 0
        (K.Buyer .+ K.l_ok <. Var 9 .>;
         (K.Buyer .+ K.l_ok1 <. Var 7 .>;
          (K.Buyer .& { 0 => (Env .+ K.l_abort <. UNIT .>; (p_end (Var 9 :: Var 7 :: Var 2 :: Var 1 :: nil)))
                      | 1 => (K.QS (Var 2) (Var 9) (V_tail_after_qs 2)) })))
    | V_send_k1 => subst_env_proc env 0
        (K.Buyer .+ K.l_ok1 <. Var 7 .>;
         (K.Buyer .& { 0 => (Env .+ K.l_abort <. UNIT .>; (p_end (Var 9 :: Var 7 :: Var 2 :: Var 1 :: nil)))
                     | 1 => (K.QS (Var 2) (Var 9) (V_tail_after_qs 2)) }))
    | V_recv_ok => subst_env_proc env 0
        (K.Buyer .& { 0 => (Env .+ K.l_abort <. UNIT .>; (p_end (Var 9 :: Var 7 :: Var 2 :: Var 1 :: nil)))
                    | 1 => (K.QS (Var 2) (Var 9) (V_tail_after_qs 2)) })
    | V_if1 => subst_env_proc env 0 (V_tail_after_qs 3)
    | V_send_env => subst_env_proc env 0
        (Env .+ K.l_ok <. UNIT .>; (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil)))
    | V_done => subst_env_proc env 0 (p_end (Var 13 :: Var 11 :: Var 6 :: Var 5 :: nil))
    end.

  Inductive E_stage := E_wait | E_done.
  Definition proc_E (st : E_stage) : process :=
    match st with E_wait => K.P_E | E_done => p_end nil end.

  Lemma proc_B_nonrec : forall env st R, proc_B env st <> p_rec R.
  Proof.
    intros env st R; destruct st; simpl;
      try (apply run_qs_ops_nonrec; discriminate);
      try (destruct idx as [|[|[|?]]]; simpl; discriminate);
      try (destruct j as [|[|[|[|?]]]]; simpl; discriminate);
      discriminate.
  Qed.

  Lemma proc_V_nonrec : forall env st R, proc_V env st <> p_rec R.
  Proof.
    intros env st R; destruct st; simpl;
      try (apply run_qs_ops_nonrec; discriminate);
      try (destruct idx as [|[|[|?]]]; simpl; discriminate);
      try (destruct j as [|[|[|[|?]]]]; simpl; discriminate);
      discriminate.
  Qed.

  Lemma proc_E_nonrec : forall st R, proc_E st <> p_rec R.
  Proof. intros st R; destruct st; simpl; discriminate. Qed.

  (* Quantum slot representation *)
  Inductive kd_wire_kind :=
  | KW_Key (kb : bool)
  | KW_Anc (p : participant).

  Definition slot_entry := (qubit_reference * participant * kd_wire_kind)%type.

  Inductive active_qs :=
  | mk_active_qs : qubit_reference -> qubit_reference -> qubit_reference -> bool -> list qs_gate -> active_qs.

  Definition aq_qa (a : active_qs) : qubit_reference :=
    match a with mk_active_qs qa _ _ _ _ => qa end.
  Definition aq_q1 (a : active_qs) : qubit_reference :=
    match a with mk_active_qs _ q1 _ _ _ => q1 end.
  Definition aq_q2 (a : active_qs) : qubit_reference :=
    match a with mk_active_qs _ _ q2 _ _ => q2 end.
  Definition aq_kb (a : active_qs) : bool :=
    match a with mk_active_qs _ _ _ kb _ => kb end.
  Definition aq_done (a : active_qs) : list qs_gate :=
    match a with mk_active_qs _ _ _ _ dn => dn end.

  Definition slot_is_in_qs (o : option active_qs) (q : qubit_reference) : bool :=
    match o with
    | None => false
    | Some a => orb (if qr_dec q (aq_qa a) then true else false)
                    (orb (if qr_dec q (aq_q1 a) then true else false)
                         (if qr_dec q (aq_q2 a) then true else false))
    end.

  Fixpoint slot_prod (k0 k1 : list bool) (base : nat) (slots : list slot_entry)
      (bqs vqs : option active_qs) (g : nat -> bool) : Complex.C :=
    match slots with
    | nil => Complex.C1
    | (q, _, KW_Key kb) :: tl =>
        let fac := if orb (slot_is_in_qs bqs q) (slot_is_in_qs vqs q)
                   then Complex.C1
                   else (if kb then Q.qow_state k1 else Q.qow_state k0) (b2n (g base)) 0%nat in
        (fac * slot_prod k0 k1 (S base) tl bqs vqs g)%C
    | (_, _, KW_Anc _) :: tl => slot_prod k0 k1 (S base) tl bqs vqs g
    end.

  Fixpoint slot_idx_opt (slots : list slot_entry) (q : qubit_reference) : option nat :=
    match slots with
    | nil => None
    | (q', _, _) :: tl =>
        if qr_dec q q' then Some 0 else option_map S (slot_idx_opt tl q)
    end.

  Definition qs_factor (k0 k1 : list bool) (N : nat) (slots : list slot_entry)
      (o : option active_qs) (g : nat -> bool) : Complex.C :=
    match o with
    | None => Complex.C1
    | Some a =>
        match slot_idx_opt slots (aq_qa a), slot_idx_opt slots (aq_q1 a), slot_idx_opt slots (aq_q2 a) with
        | Some ia, Some i1, Some i2 =>
            eval_qs_ops (aq_done a) (qs_init_fn (if aq_kb a then Q.qow_state k1 else Q.qow_state k0))
              (g (N + ia)) (g (N + i1)) (g (N + i2))
        | _, _, _ => Complex.C0
        end
    end.

  Definition kd_slots_ok (qs0 qs : quantum_state) (slots : list slot_entry) : Prop :=
    let N := qstate_dim qs0 in
    qstate_dim qs = N + length slots /\
    NoDup (map (fun '(q, _, _) => q) slots) /\
    (forall r owner idx, qstate_map qs0 r = Some (owner, idx) ->
       qstate_map qs r = Some (owner, idx)) /\
    (forall k q owner wk, nth_error slots k = Some (q, owner, wk) ->
       qstate_map qs0 q = None /\ qstate_map qs q = Some (owner, N + k)) /\
    (forall r, qstate_map qs0 r = None ->
       ~ In r (map (fun '(q, _, _) => q) slots) ->
       qstate_map qs r = None).

  Definition kd_qamp (qs0 : quantum_state) (k0 k1 : list bool) (qs : quantum_state)
      (slots : list slot_entry) (bqs vqs : option active_qs) : Prop :=
    let N := qstate_dim qs0 in
    let v0 := qstate_vec qs0 in
    exists (c : Complex.C) (Hdim : qstate_dim qs = N + length slots),
      c <> Complex.C0 /\
      forall g, amp (N + length slots) (transport_state_vector Hdim (qstate_vec qs)) g =
        (c * amp N v0 g * slot_prod k0 k1 N slots bqs vqs g *
         qs_factor k0 k1 N slots bqs g * qs_factor k0 k1 N slots vqs g)%C.

  Lemma slot_idx_opt_nth : forall slots q k,
    slot_idx_opt slots q = Some k ->
    exists owner wk, nth_error slots k = Some (q, owner, wk).
  Proof.
    induction slots as [|[[qh oh] wh] tl IH]; intros q k H; simpl in H; [discriminate|].
    destruct (qr_dec q qh) as [->|Hne].
    - inversion H; subst; exists oh, wh; reflexivity.
    - destruct (slot_idx_opt tl q) as [k'|] eqn:E; simpl in H; [|discriminate].
      inversion H; subst; exact (IH q k' E).
  Qed.

  Lemma nth_slot_idx_opt : forall slots k q owner wk,
    NoDup (map (fun '(q', _, _) => q') slots) ->
    nth_error slots k = Some (q, owner, wk) ->
    slot_idx_opt slots q = Some k.
  Proof.
    induction slots as [|[[qh oh] wh] tl IH]; intros [|k'] q ow wk Hnd Hnth; simpl in *; try discriminate.
    - inversion Hnth; subst; destruct (qr_dec q q); [reflexivity|contradiction].
    - inversion Hnd as [|? ? Hni Hnd']; subst.
      destruct (qr_dec q qh) as [->|Hne].
      + exfalso; apply Hni; apply nth_error_In in Hnth; apply in_map_iff; exists (qh, ow, wk); auto.
      + rewrite (IH k' q ow wk Hnd' Hnth); reflexivity.
  Qed.

  Lemma slot_prod_upd_outside : forall k0 k1 base slots bqs vqs g w b,
    (forall k q ow kb, nth_error slots k = Some (q, ow, KW_Key kb) ->
       orb (slot_is_in_qs bqs q) (slot_is_in_qs vqs q) = false ->
       w <> base + k) ->
    slot_prod k0 k1 base slots bqs vqs (upd_bit g w b) =
    slot_prod k0 k1 base slots bqs vqs g.
  Proof.
    intros k0 k1 base slots; revert base; induction slots as [|[[q ow] [kb|p]] tl IH]; intros base bqs vqs g w b Hne; simpl; [reflexivity| |].
    - f_equal.
      + destruct (orb (slot_is_in_qs bqs q) (slot_is_in_qs vqs q)) eqn:Ein; [reflexivity|].
        assert (Hwb : w <> base) by (pose proof (Hne 0 q ow kb eq_refl Ein) as Hpp0; lia).
        rewrite upd_bit_neq by lia; reflexivity.
      + apply IH; intros k q' ow' kb' Hk Ein; pose proof (Hne (S k) q' ow' kb' Hk Ein) as Hpp1; lia.
    - apply IH; intros k q' ow' kb' Hk Ein; pose proof (Hne (S k) q' ow' kb' Hk Ein) as Hpp1; lia.
  Qed.

  Lemma slot_prod_shift_ins : forall k0 k1 base j slots bqs vqs b g,
    j <= base ->
    slot_prod k0 k1 (S base) slots bqs vqs (ins_bit j b g) =
    slot_prod k0 k1 base slots bqs vqs g.
  Proof.
    intros k0 k1 base j slots; revert base; induction slots as [|[[q ow] [kb|p]] tl IH]; intros base bqs vqs b g Hle; simpl; [reflexivity| |].
    - f_equal.
      + rewrite ins_bit_gt by lia; replace (S base - 1) with base by lia; reflexivity.
      + exact (IH (S base) bqs vqs b g ltac:(lia)).
    - exact (IH (S base) bqs vqs b g ltac:(lia)).
  Qed.

  Lemma slot_prod_ins_remove : forall k0 k1 base slots k q ow wk bqs vqs b g,
    nth_error slots k = Some (q, ow, wk) ->
    (match wk with KW_Anc _ => True | KW_Key _ => orb (slot_is_in_qs bqs q) (slot_is_in_qs vqs q) = true end) ->
    slot_prod k0 k1 base slots bqs vqs (ins_bit (base + k) b g) =
    slot_prod k0 k1 base (firstn k slots ++ skipn (S k) slots) bqs vqs g.
  Proof.
    intros k0 k1 base slots; revert base; induction slots as [|[[qh oh] wh] tl IH]; intros base [|k'] q ow wk bqs vqs b g Hnth Hskip; simpl in *; try discriminate.
    - inversion Hnth; subst qh oh wh.
      destruct wk as [kb|p]; simpl; [rewrite Hskip, Cmult_1_l|]; rewrite Nat.add_0_r;
        exact (slot_prod_shift_ins k0 k1 base base tl bqs vqs b g (le_n base)).
    - destruct wh as [kb|p]; simpl.
      + rewrite ins_bit_lt by lia; f_equal; replace (base + S k') with (S base + k') by lia;
          exact (IH (S base) k' q ow wk bqs vqs b g Hnth Hskip).
      + replace (base + S k') with (S base + k') by lia;
          exact (IH (S base) k' q ow wk bqs vqs b g Hnth Hskip).
  Qed.

  Lemma slot_prod_app_key : forall k0 k1 base slots q ow kb bqs vqs g,
    orb (slot_is_in_qs bqs q) (slot_is_in_qs vqs q) = false ->
    slot_prod k0 k1 base (slots ++ (q, ow, KW_Key kb) :: nil) bqs vqs g =
      (slot_prod k0 k1 base slots bqs vqs g *
       (if kb then Q.qow_state k1 else Q.qow_state k0) (b2n (g (base + length slots)%nat)) 0%nat)%C.
  Proof.
    intros k0 k1 base slots; revert base; induction slots as [|[[qh oh] [kh|ph]] tl IH]; intros base q ow kb bqs vqs g Hni; simpl.
    - rewrite Nat.add_0_r, Hni; lca.
    - rewrite IH by exact Hni; replace (S base + length tl) with (base + S (length tl)) by lia; lca.
    - rewrite IH by exact Hni; replace (S base + length tl) with (base + S (length tl)) by lia; reflexivity.
  Qed.

  Lemma slot_prod_app_anc : forall k0 k1 base slots q ow p bqs vqs g,
    slot_prod k0 k1 base (slots ++ (q, ow, KW_Anc p) :: nil) bqs vqs g =
    slot_prod k0 k1 base slots bqs vqs g.
  Proof.
    intros k0 k1 base slots; revert base; induction slots as [|[[qh oh] [kh|ph]] tl IH]; intros base q ow p bqs vqs g; simpl; [reflexivity|f_equal; apply IH|apply IH].
  Qed.

  Lemma slot_prod_ext_in_qs : forall k0 k1 base slots b1 v1 b2 v2 g,
    (forall q, In q (map (fun '(q', _, _) => q') slots) ->
       orb (slot_is_in_qs b1 q) (slot_is_in_qs v1 q) =
       orb (slot_is_in_qs b2 q) (slot_is_in_qs v2 q)) ->
    slot_prod k0 k1 base slots b1 v1 g = slot_prod k0 k1 base slots b2 v2 g.
  Proof.
    intros k0 k1 base slots; revert base; induction slots as [|[[qh oh] [kh|ph]] tl IH]; intros base b1 v1 b2 v2 g Heq; simpl; [reflexivity| |].
    - rewrite (Heq qh (or_introl eq_refl)); f_equal.
      apply IH; intros q Hq; exact (Heq q (or_intror Hq)).
    - apply IH; intros q Hq; exact (Heq q (or_intror Hq)).
  Qed.

  Lemma slot_prod_toggle_pair : forall k0 k1 base slots q1 q2 kb o1 o2 bqs_new bqs_old other g i1 i2,
    NoDup (map (fun '(q, _, _) => q) slots) ->
    q1 <> q2 ->
    nth_error slots i1 = Some (q1, o1, KW_Key kb) ->
    nth_error slots i2 = Some (q2, o2, KW_Key kb) ->
    slot_is_in_qs bqs_old q1 = false -> slot_is_in_qs bqs_old q2 = false ->
    slot_is_in_qs other q1 = false -> slot_is_in_qs other q2 = false ->
    slot_is_in_qs bqs_new q1 = true -> slot_is_in_qs bqs_new q2 = true ->
    (forall q, q <> q1 -> q <> q2 ->
       orb (slot_is_in_qs bqs_new q) (slot_is_in_qs other q) =
       orb (slot_is_in_qs bqs_old q) (slot_is_in_qs other q)) ->
    slot_prod k0 k1 base slots bqs_old other g =
      ((if kb then Q.qow_state k1 else Q.qow_state k0) (b2n (g (base + i1)%nat)) 0%nat *
       (if kb then Q.qow_state k1 else Q.qow_state k0) (b2n (g (base + i2)%nat)) 0%nat *
       slot_prod k0 k1 base slots bqs_new other g)%C.
  Proof.
    intros k0 k1 base slots q1 q2 kb o1 o2 bqs_new bqs_old other g i1 i2 Hnd Hne H1 H2.
    assert (Hone : forall ss b qx ox kx ix,
      NoDup (map (fun '(q, _, _) => q) ss) ->
      nth_error ss ix = Some (qx, ox, KW_Key kx) ->
      slot_is_in_qs bqs_old qx = false -> slot_is_in_qs other qx = false ->
      slot_is_in_qs bqs_new qx = true ->
      (forall q, In q (map (fun '(q', _, _) => q') ss) -> q <> qx ->
         orb (slot_is_in_qs bqs_new q) (slot_is_in_qs other q) =
         orb (slot_is_in_qs bqs_old q) (slot_is_in_qs other q)) ->
      slot_prod k0 k1 b ss bqs_old other g =
        ((if kx then Q.qow_state k1 else Q.qow_state k0) (b2n (g (b + ix)%nat)) 0%nat *
         slot_prod k0 k1 b ss bqs_new other g)%C).
    { induction ss as [|[[qh oh] wh] tl IH]; intros b qx ox kx [|ix'] Hnd' Hx Ho Hot Hn He; simpl in *; try discriminate.
      - inversion Hx; subst; inversion Hnd' as [|? ? Hni _]; subst.
        rewrite Ho, Hot, Hn, Nat.add_0_r; simpl; rewrite Cmult_1_l.
        rewrite (slot_prod_ext_in_qs k0 k1 (S b) tl bqs_old other bqs_new other g).
        + reflexivity.
        + intros q Hq; symmetry; apply He; [right; exact Hq | intro; subst; exact (Hni Hq)].
      - inversion Hnd' as [|? ? Hni Hnd'']; subst; destruct wh as [kh|ph].
        + rewrite <- He; [|left; reflexivity | intro; subst; apply Hni; apply nth_error_In in Hx; apply in_map_iff; exists (qx, ox, KW_Key kx); auto].
          replace (b + S ix') with (S b + ix') by lia.
          rewrite (IH (S b) qx ox kx ix' Hnd'' Hx Ho Hot Hn (fun q Hq => He q (or_intror Hq))); lca.
        + replace (b + S ix') with (S b + ix') by lia.
          exact (IH (S b) qx ox kx ix' Hnd'' Hx Ho Hot Hn (fun q Hq => He q (or_intror Hq))). }
    revert base i1 i2 Hnd H1 H2.
    induction slots as [|[[qh oh] wh] tl IH]; intros base i1 i2 Hnd H1 H2 Ho1 Ho2 Hot1 Hot2 Hn1 Hn2 Heq; simpl in *; [destruct i1; discriminate|].
    inversion Hnd as [|? ? Hni Hnd']; subst.
    destruct (Nat.eq_dec i1 0) as [->|Hi1]; destruct (Nat.eq_dec i2 0) as [->|Hi2].
    - simpl in H1, H2; inversion H1; inversion H2; subst; contradiction.
    - destruct i2 as [|i2']; [contradiction|]; simpl in H1, H2; inversion H1; subst.
      rewrite Ho1, Hot1, Hn1, Nat.add_0_r; simpl; rewrite Cmult_1_l.
      replace (base + S i2') with (S base + i2') by lia.
      rewrite (Hone tl (S base) q2 o2 kb i2' Hnd' H2 Ho2 Hot2 Hn2
        (fun q Hq Hnq2 => Heq q (fun He => Hni (eq_ind q (fun x => In x _) Hq _ He)) Hnq2)); lca.
    - destruct i1 as [|i1']; [contradiction|]; simpl in H1, H2; inversion H2; subst.
      rewrite Ho2, Hot2, Hn2, Nat.add_0_r; simpl; rewrite Cmult_1_l.
      replace (base + S i1') with (S base + i1') by lia.
      rewrite (Hone tl (S base) q1 o1 kb i1' Hnd' H1 Ho1 Hot1 Hn1
        (fun q Hq Hnq1 => Heq q Hnq1 (fun He => Hni (eq_ind q (fun x => In x _) Hq _ He)))); lca.
    - destruct i1 as [|i1']; [contradiction|]; destruct i2 as [|i2']; [contradiction|]; simpl in H1, H2.
      destruct wh as [kh|ph].
      + assert (Q1 : qh <> q1) by (intro; subst; apply Hni; apply nth_error_In in H1; apply in_map_iff; exists (q1, o1, KW_Key kb); auto).
        assert (Q2 : qh <> q2) by (intro; subst; apply Hni; apply nth_error_In in H2; apply in_map_iff; exists (q2, o2, KW_Key kb); auto).
        rewrite Heq by assumption; replace (base + S i1') with (S base + i1') by lia; replace (base + S i2') with (S base + i2') by lia.
        rewrite (IH (S base) i1' i2' Hnd' H1 H2 Ho1 Ho2 Hot1 Hot2 Hn1 Hn2 Heq); lca.
      + replace (base + S i1') with (S base + i1') by lia; replace (base + S i2') with (S base + i2') by lia.
        exact (IH (S base) i1' i2' Hnd' H1 H2 Ho1 Ho2 Hot1 Hot2 Hn1 Hn2 Heq).
  Qed.

  Lemma slot_prod_swap_comm : forall k0 k1 base slots bqs vqs g,
    slot_prod k0 k1 base slots bqs vqs g = slot_prod k0 k1 base slots vqs bqs g.
  Proof.
    intros k0 k1 base slots; revert base; induction slots as [|[[qh oh] [kh|ph]] tl IH]; intros base bqs vqs g; simpl; [reflexivity| |apply IH].
    rewrite orb_comm; f_equal; apply IH.
  Qed.

  Lemma slot_prod_update_owner : forall k0 k1 base slots k q o1 o2 wk bqs vqs g,
    nth_error slots k = Some (q, o1, wk) ->
    slot_prod k0 k1 base (firstn k slots ++ (q, o2, wk) :: skipn (S k) slots) bqs vqs g =
    slot_prod k0 k1 base slots bqs vqs g.
  Proof.
    intros k0 k1 base slots; revert base; induction slots as [|[[qh oh] wh] tl IH]; intros base [|k'] q o1 o2 wk bqs vqs g Hk; simpl in *; try discriminate.
    - inversion Hk; subst; reflexivity.
    - destruct wh as [kb|p]; [f_equal|]; exact (IH (S base) k' q o1 o2 wk bqs vqs g Hk).
  Qed.

  Lemma slot_idx_opt_update_owner : forall slots k q o1 o2 wk r,
    nth_error slots k = Some (q, o1, wk) ->
    slot_idx_opt (firstn k slots ++ (q, o2, wk) :: skipn (S k) slots) r =
    slot_idx_opt slots r.
  Proof.
    induction slots as [|[[qh oh] wh] tl IH]; intros [|k'] q o1 o2 wk r Hk; simpl in *; try discriminate.
    - inversion Hk; subst; reflexivity.
    - destruct (qr_dec r qh); [reflexivity | f_equal; exact (IH k' q o1 o2 wk r Hk)].
  Qed.

  Lemma slot_idx_opt_app_left : forall slots x r,
    slot_idx_opt slots r <> None ->
    slot_idx_opt (slots ++ x :: nil) r = slot_idx_opt slots r.
  Proof.
    induction slots as [|[[qh oh] wh] tl IH]; intros x r Hnn; simpl in *; [contradiction|].
    destruct (qr_dec r qh); [reflexivity|].
    destruct (slot_idx_opt tl r) as [k'|] eqn:E; simpl in Hnn; [|contradiction].
    f_equal; rewrite <- E; exact (IH x r ltac:(congruence)).
  Qed.

  Lemma slot_idx_opt_remove_lt : forall slots k q ow wk r idx,
    nth_error slots k = Some (q, ow, wk) ->
    slot_idx_opt slots r = Some idx ->
    r <> q ->
    slot_idx_opt (firstn k slots ++ skipn (S k) slots) r = Some (shift_wire_index k idx).
  Proof.
    induction slots as [|[[qh oh] wh] tl IH]; intros [|k'] q ow wk r idx Hk Hr Hne; simpl in *; try discriminate.
    - inversion Hk; subst qh oh wh.
      destruct (qr_dec r q); [contradiction|].
      destruct (slot_idx_opt tl r) as [j|] eqn:E; simpl in Hr; [|discriminate].
      inversion Hr; subst idx; unfold shift_wire_index; simpl; reflexivity.
    - destruct (qr_dec r qh) as [->|Hrne].
      + inversion Hr; subst idx; reflexivity.
      + destruct (slot_idx_opt tl r) as [j|] eqn:E; simpl in Hr; [|discriminate].
        inversion Hr; subst idx; rewrite (IH k' q ow wk r j Hk E Hne); simpl.
        f_equal; unfold shift_wire_index.
        destruct (Nat.ltb_spec k' j); destruct (Nat.ltb_spec (S k') (S j)); lia.
  Qed.

  Lemma slots_split_at : forall (slots : list slot_entry) k e,
    nth_error slots k = Some e ->
    slots = firstn k slots ++ e :: skipn (S k) slots.
  Proof.
    induction slots as [|h tl IH]; intros [|k'] e Hk; simpl in *; try discriminate.
    - inversion Hk; reflexivity.
    - f_equal; exact (IH k' e Hk).
  Qed.

  Lemma nodup_remove_at : forall (slots : list slot_entry) k e,
    NoDup (map (fun '(q, _, _) => q) slots) ->
    nth_error slots k = Some e ->
    NoDup (map (fun '(q, _, _) => q) (firstn k slots ++ skipn (S k) slots)).
  Proof.
    intros slots k [[q ow] wk] Hnd Hk.
    rewrite (slots_split_at slots k (q, ow, wk) Hk) in Hnd.
    rewrite !map_app in Hnd |- *; simpl in Hnd.
    exact (proj1 (Coq.Lists.List.NoDup_remove _ _ _ Hnd)).
  Qed.

  Lemma slots_newq_ok : forall qs0 qs qs' slots p q_new wk,
    kd_slots_ok qs0 qs slots ->
    ~ In q_new (map fst (elems qubit_reference (participant * nat) (qstate_map qs))) ->
    qstate_dim qs' = S (qstate_dim qs) ->
    qstate_map qs' q_new = Some (p, qstate_dim qs) ->
    (forall r, r <> q_new -> qstate_map qs' r = qstate_map qs r) ->
    kd_slots_ok qs0 qs' (slots ++ (q_new, p, wk) :: nil) /\
    qstate_map qs0 q_new = None /\
    ~ In q_new (map (fun '(q, _, _) => q) slots).
  Proof.
    intros qs0 qs qs' slots p q_new wk [Hdim [Hnd [Hsp [Hnth Hno]]]] Hfresh Hdim' Hq' Hneq'.
    assert (Hq0 : qstate_map qs0 q_new = None).
    { destruct (qstate_map qs0 q_new) as [[ow idx]|] eqn:E; [|reflexivity].
      exfalso; apply Hfresh; apply in_map_iff; exists (q_new, (ow, idx)); split; [reflexivity|].
      apply (proj2 (proj2 (specs _ _ _) q_new (ow, idx))); exact (Hsp _ _ _ E). }
    assert (Hni : ~ In q_new (map (fun '(q, _, _) => q) slots)).
    { intro Hin; apply in_map_iff in Hin as [[[q' ow'] wk'] [Heq Hin]]. simpl in Heq; subst q'.
      apply In_nth_error in Hin as [k Hk]; destruct (Hnth k q_new ow' wk' Hk) as [_ Hlk].
      apply Hfresh; apply in_map_iff; exists (q_new, (ow', qstate_dim qs0 + k)); split; [reflexivity|].
      apply (proj2 (proj2 (specs _ _ _) q_new _)); exact Hlk. }
    split; [|split; assumption].
    unfold kd_slots_ok; split; [|split; [|split; [|split]]].
    - rewrite length_app; simpl; lia.
    - rewrite map_app; simpl.
      clear - Hnd Hni; induction slots as [|[[q0 ow0] w0] tl IH]; simpl in *.
      + constructor; [auto|constructor].
      + inversion Hnd; subst; constructor;
          [intro Hin; apply in_app_or in Hin as [?|[<-|[]]]; [auto | apply Hni; left; reflexivity]
          |apply IH; [assumption | intro Hin; apply Hni; right; exact Hin]].
    - intros r ow idx Hr; assert (r <> q_new) by (intro; subst; congruence).
      rewrite Hneq' by assumption; exact (Hsp r ow idx Hr).
    - intros k q ow wk' Hk.
      destruct (Nat.lt_ge_cases k (length slots)) as [Hlt|Hge].
      + rewrite nth_error_app1 in Hk by exact Hlt.
        destruct (Hnth k q ow wk' Hk) as [H0 Hl].
        assert (q <> q_new) by (intro; subst; apply Hni; apply nth_error_In in Hk; apply in_map_iff; exists (q_new, ow, wk'); auto).
        split; [exact H0 | rewrite Hneq' by assumption; exact Hl].
      + rewrite nth_error_app2 in Hk by exact Hge.
        destruct (k - length slots) as [|d] eqn:Ed; simpl in Hk; [|destruct d; discriminate].
        inversion Hk; subst q ow wk'; assert (k = length slots) by lia; subst k.
        split; [exact Hq0 | rewrite <- Hdim; exact Hq'].
    - intros r Hr0 Hrni; rewrite map_app in Hrni; simpl in Hrni.
      assert (r <> q_new) by (intro; subst; apply Hrni; apply in_or_app; right; left; reflexivity).
      rewrite Hneq' by assumption; apply Hno; [exact Hr0 | intro Hin; apply Hrni; apply in_or_app; left; exact Hin].
  Qed.

  Lemma slots_transfer_ok : forall qs0 qs qs' slots k q o1 o2 wk,
    kd_slots_ok qs0 qs slots ->
    nth_error slots k = Some (q, o1, wk) ->
    qstate_dim qs' = qstate_dim qs ->
    qstate_map qs' q = Some (o2, qstate_dim qs0 + k) ->
    (forall r, r <> q -> qstate_map qs' r = qstate_map qs r) ->
    kd_slots_ok qs0 qs' (firstn k slots ++ (q, o2, wk) :: skipn (S k) slots).
  Proof.
    intros qs0 qs qs' slots k q o1 o2 wk [Hdim [Hnd [Hsp [Hnth Hno]]]] Hk Hdim' Hq' Hneq'.
    pose proof (slots_split_at slots k (q, o1, wk) Hk) as Hsp_s.
    assert (Hk_lt : k < length slots) by (apply nth_error_Some; congruence).
    assert (Hq0 : qstate_map qs0 q = None) by exact (proj1 (Hnth k q o1 wk Hk)).
    unfold kd_slots_ok; split; [|split; [|split; [|split]]].
    - rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; simpl; lia.
    - rewrite map_app; simpl; rewrite Hsp_s, map_app in Hnd; simpl in Hnd; exact Hnd.
    - intros r ow idx Hr; assert (r <> q) by (intro; subst; congruence).
      rewrite Hneq' by assumption; exact (Hsp r ow idx Hr).
    - intros k' q' ow' wk' Hk'.
      destruct (Nat.lt_ge_cases k' k) as [Hlt|Hge].
      + rewrite nth_error_app1 in Hk' by (rewrite length_firstn; lia).
        rewrite nth_error_firstn, (proj2 (Nat.ltb_lt k' k) Hlt) in Hk'.
        destruct (Hnth k' q' ow' wk' Hk') as [H0 Hl].
        assert (q' <> q) by (intro; subst; rewrite Hsp_s, map_app in Hnd; simpl in Hnd;
          assert (In q (map (fun '(qx, _, _) => qx) (firstn k slots)))
            by (apply in_map_iff; exists (q, ow', wk'); split; [reflexivity | apply (nth_error_In (firstn k slots) k'); rewrite nth_error_firstn, (proj2 (Nat.ltb_lt k' k) Hlt); exact Hk']);
          exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_introl H)))).
        split; [exact H0 | rewrite Hneq' by assumption; exact Hl].
      + rewrite nth_error_app2 in Hk' by (rewrite length_firstn; lia).
        rewrite length_firstn, Nat.min_l in Hk' by lia.
        destruct (k' - k) as [|d] eqn:Ed; cbn [nth_error] in Hk'.
        * inversion Hk'; subst q' ow' wk'; assert (k' = k) by lia; subst k'; split; [exact Hq0 | exact Hq'].
        * rewrite nth_error_skipn in Hk'; replace (S k + d) with k' in Hk' by lia.
          destruct (Hnth k' q' ow' wk' Hk') as [H0 Hl].
          assert (q' <> q) by (intro; subst; rewrite Hsp_s, map_app in Hnd; simpl in Hnd;
            assert (In q (map (fun '(qx, _, _) => qx) (skipn (S k) slots)))
              by (apply in_map_iff; exists (q, ow', wk'); split; [reflexivity | apply (nth_error_In (skipn (S k) slots) d); rewrite nth_error_skipn; replace (S k + d) with k' by lia; exact Hk']);
            exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_intror H)))).
          split; [exact H0 | rewrite Hneq' by assumption; exact Hl].
    - intros r Hr0 Hrni; assert (r <> q) by (intro; subst; apply Hrni; rewrite map_app; apply in_or_app; right; left; reflexivity).
      rewrite Hneq' by assumption; apply Hno; [exact Hr0|].
      intro Hin; rewrite Hsp_s, map_app in Hin; simpl in Hin; rewrite map_app in Hrni; simpl in Hrni;
      apply Hrni; apply in_app_or in Hin as [H1|[<-|H2]];
        [apply in_or_app; left; exact H1 | contradiction | apply in_or_app; right; right; exact H2].
  Qed.

  Lemma slots_remove_ok : forall qs0 qs qs' slots k q ow wk,
    kd_slots_ok qs0 qs slots ->
    nth_error slots k = Some (q, ow, wk) ->
    qstate_dim qs' = Nat.pred (qstate_dim qs) ->
    qstate_map qs' = remove_and_reindex_qubit_map (qstate_map qs) q (qstate_dim qs0 + k) ->
    kd_slots_ok qs0 qs' (firstn k slots ++ skipn (S k) slots).
  Proof.
    intros qs0 qs qs' slots k q ow wk [Hdim [Hnd [Hsp [Hnth Hno]]]] Hk Hdim' Hmap'.
    pose proof (slots_split_at slots k (q, ow, wk) Hk) as Hsp_s.
    assert (Hk_lt : k < length slots) by (apply nth_error_Some; congruence).
    unfold kd_slots_ok; split; [|split; [|split; [|split]]].
    - rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; lia.
    - exact (nodup_remove_at slots k (q, ow, wk) Hnd Hk).
    - intros r or' idx Hr.
      assert (Hrq : r <> q) by (intro; subst; pose proof (proj1 (Hnth k q ow wk Hk)) as Hpp2; congruence).
      assert (Hlt : idx < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 r or' idx Hr).
      rewrite Hmap', remove_and_reindex_lookup_neq by exact Hrq; rewrite (Hsp r or' idx Hr); simpl.
      unfold shift_qubit_index, shift_wire_index; simpl; destruct (Nat.ltb_spec (qstate_dim qs0 + k) idx); [lia | reflexivity].
    - intros k' q' ow' wk' Hk'.
      destruct (Nat.lt_ge_cases k' k) as [Hlt|Hge].
      + rewrite nth_error_app1 in Hk' by (rewrite length_firstn; lia).
        rewrite nth_error_firstn, (proj2 (Nat.ltb_lt k' k) Hlt) in Hk'.
        destruct (Hnth k' q' ow' wk' Hk') as [H0 Hl].
        assert (q' <> q) by (intro; subst; rewrite Hsp_s, map_app in Hnd; simpl in Hnd;
          assert (In q (map (fun '(qx, _, _) => qx) (firstn k slots)))
            by (apply in_map_iff; exists (q, ow', wk'); split; [reflexivity | apply (nth_error_In (firstn k slots) k'); rewrite nth_error_firstn, (proj2 (Nat.ltb_lt k' k) Hlt); exact Hk']);
          exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_introl H)))).
        split; [exact H0 | rewrite Hmap', remove_and_reindex_lookup_neq by exact H; rewrite Hl; simpl;
          unfold shift_qubit_index, shift_wire_index; simpl; destruct (Nat.ltb_spec (qstate_dim qs0 + k) (qstate_dim qs0 + k')); [lia | reflexivity]].
      + rewrite nth_error_app2 in Hk' by (rewrite length_firstn; lia).
        rewrite length_firstn, Nat.min_l in Hk' by lia; rewrite nth_error_skipn in Hk'.
        replace (S k + (k' - k)) with (S k') in Hk' by lia.
        destruct (Hnth (S k') q' ow' wk' Hk') as [H0 Hl].
        assert (q' <> q) by (intro; subst; rewrite Hsp_s, map_app in Hnd; simpl in Hnd;
          assert (In q (map (fun '(qx, _, _) => qx) (skipn (S k) slots)))
            by (apply in_map_iff; exists (q, ow', wk'); split; [reflexivity | apply (nth_error_In (skipn (S k) slots) (k' - k)); rewrite nth_error_skipn; replace (S k + (k' - k)) with (S k') by lia; exact Hk']);
          exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_intror H)))).
        split; [exact H0 | rewrite Hmap', remove_and_reindex_lookup_neq by exact H; rewrite Hl; simpl;
          unfold shift_qubit_index, shift_wire_index; simpl; destruct (Nat.ltb_spec (qstate_dim qs0 + k) (qstate_dim qs0 + S k')); [do 2 f_equal; lia | lia]].
    - intros r Hr0 Hrni.
      destruct (qr_dec r q) as [->|Hne]; [rewrite Hmap', remove_and_reindex_lookup_eq; reflexivity|].
      rewrite Hmap', remove_and_reindex_lookup_neq by exact Hne.
      assert (Hnot : ~ In r (map (fun '(qx, _, _) => qx) slots)).
      { rewrite Hsp_s, map_app; simpl; intro Hin; apply in_app_or in Hin as [?|[<-|?]];
          [apply Hrni; rewrite map_app; apply in_or_app; left; auto | contradiction | apply Hrni; rewrite map_app; apply in_or_app; right; auto]. }
      rewrite (Hno r Hr0 Hnot); reflexivity.
  Qed.

  (* Key ownership schedule *)
  Definition key_owner (j : nat) (s_st : S_stage) (b_st : B_stage) (v_st : V_stage) : participant :=
    let sent_s := match s_st with S_qow j0 | S_send j0 _ => j <? j0 | S_done => true end in
    if negb sent_s then K.Seller
    else match j with
         | 0 => match b_st with B_recv _ | B_qs_newq 0 | B_qs_run 0 _ _ _ _ _ | B_qs_meas 0 _ _ _ | B_qs_newq 1 | B_qs_run 1 _ _ _ _ _ | B_qs_meas 1 _ _ _ | B_if0 | B_send_k0 => K.Buyer | _ => K.Verif end
         | 1 => K.Buyer
         | 2 => match b_st with B_recv _ | B_qs_newq 0 | B_qs_run 0 _ _ _ _ _ | B_qs_meas 0 _ _ _ | B_qs_newq 1 | B_qs_run 1 _ _ _ _ _ | B_qs_meas 1 _ _ _ | B_if0 | B_send_k0 | B_send_k1 => K.Buyer | _ => K.Verif end
         | 3 => K.Buyer
         | 4 => match v_st with V_recv _ | V_qs_newq 0 | V_qs_run 0 _ _ _ _ _ | V_qs_meas 0 _ _ _ | V_qs_newq 1 | V_qs_run 1 _ _ _ _ _ | V_qs_meas 1 _ _ _ | V_recv_b0 | V_recv_b1 | V_if0 | V_send_k0 => K.Verif | _ => K.Buyer end
         | 5 => K.Verif
         | 6 => match v_st with V_recv _ | V_qs_newq 0 | V_qs_run 0 _ _ _ _ _ | V_qs_meas 0 _ _ _ | V_qs_newq 1 | V_qs_run 1 _ _ _ _ _ | V_qs_meas 1 _ _ _ | V_recv_b0 | V_recv_b1 | V_if0 | V_send_k0 | V_send_k1 => K.Verif | _ => K.Buyer end
         | _ => K.Verif
         end.

  Lemma key_owner_B_qs_step : forall k s_st idx qa q1 q2 dn rm v_st,
    key_owner k s_st (B_qs_run idx qa q1 q2 dn rm) v_st = key_owner k s_st (B_qs_newq idx) v_st /\
    key_owner k s_st (B_qs_meas idx qa q1 q2) v_st = key_owner k s_st (B_qs_newq idx) v_st.
  Proof.
    intros k s_st idx qa q1 q2 dn rm v_st.
    split; unfold key_owner; cbv zeta; destruct (negb _); try reflexivity;
      destruct k as [|[|[|?]]]; try reflexivity; destruct idx as [|[|?]]; reflexivity.
  Qed.

  Lemma key_owner_B_after_meas : forall k s_st idx qa q1 q2 v_st,
    idx < 4 ->
    key_owner k s_st (B_after_meas idx) v_st = key_owner k s_st (B_qs_meas idx qa q1 q2) v_st.
  Proof.
    intros k s_st idx qa q1 q2 v_st Hidx.
    unfold key_owner; cbv zeta; destruct (negb _); try reflexivity;
      destruct k as [|[|[|?]]]; try reflexivity;
      destruct idx as [|[|[|[|?]]]]; try lia; reflexivity.
  Qed.

  Lemma key_owner_V_qs_step : forall k s_st b_st idx qa q1 q2 dn rm,
    key_owner k s_st b_st (V_qs_run idx qa q1 q2 dn rm) = key_owner k s_st b_st (V_qs_newq idx) /\
    key_owner k s_st b_st (V_qs_meas idx qa q1 q2) = key_owner k s_st b_st (V_qs_newq idx).
  Proof.
    intros k s_st b_st idx qa q1 q2 dn rm.
    split; unfold key_owner; cbv zeta; destruct (negb _); try reflexivity;
      destruct k as [|[|[|[|[|[|[|?]]]]]]]; try reflexivity; destruct idx as [|[|?]]; reflexivity.
  Qed.

  Lemma key_owner_V_after_meas : forall k s_st b_st idx qa q1 q2,
    idx < 4 ->
    key_owner k s_st b_st (V_after_meas idx) = key_owner k s_st b_st (V_qs_meas idx qa q1 q2).
  Proof.
    intros k s_st b_st idx qa q1 q2 Hidx.
    unfold key_owner; cbv zeta; destruct (negb _); try reflexivity;
      destruct k as [|[|[|[|[|[|[|?]]]]]]]; try reflexivity;
      destruct idx as [|[|[|[|?]]]]; try lia; reflexivity.
  Qed.

  Lemma key_owner_S_verif_step : forall k j q_s b_st,
    4 <= j < 8 -> k < j ->
    key_owner k (if j <? 7 then S_qow (S j) else S_done) b_st
                (if j =? 7 then V_qs_newq 0 else V_recv (S (j - 4))) =
    key_owner k (S_send j q_s) b_st (V_recv (j - 4)).
  Proof.
    intros k j q_s b_st Hj Hkj.
    unfold key_owner; cbv zeta.
    assert (E1 : k <? j = true) by (apply Nat.ltb_lt; lia).
    rewrite E1.
    destruct (j <? 7) eqn:E7.
    - assert (E2 : k <? S j = true) by (apply Nat.ltb_lt; lia).
      rewrite E2.
      assert (En7 : j =? 7 = false) by (apply Nat.eqb_neq; apply Nat.ltb_lt in E7; lia).
      rewrite En7; simpl; destruct k as [|[|[|[|[|[|[|?]]]]]]]; reflexivity.
    - assert (Ej7 : j = 7) by (apply Nat.ltb_ge in E7; lia).
      subst j; simpl; destruct k as [|[|[|[|[|[|[|?]]]]]]]; reflexivity.
  Qed.

  Lemma key_owner_S_verif_eq : forall j b_st,
    4 <= j < 8 ->
    key_owner j (if j <? 7 then S_qow (S j) else S_done) b_st
                (if j =? 7 then V_qs_newq 0 else V_recv (S (j - 4))) = K.Verif.
  Proof.
    intros j b_st Hj.
    unfold key_owner; cbv zeta.
    do 8 (destruct j as [|j]; [lia || reflexivity | ]); lia.
  Qed.

  Definition b_stage_rank (st : B_stage) : nat :=
    match st with
    | B_recv j => j
    | B_qs_newq 0 => 4 | B_qs_run 0 _ _ _ _ _ => 5 | B_qs_meas 0 _ _ _ => 6
    | B_qs_newq 1 => 7 | B_qs_run 1 _ _ _ _ _ => 8 | B_qs_meas 1 _ _ _ => 9
    | B_if0 => 10 | B_send_k0 => 11 | B_send_k1 => 12 | B_recv_v0 => 13 | B_recv_v1 => 14
    | B_qs_newq 2 => 15 | B_qs_run 2 _ _ _ _ _ => 16 | B_qs_meas 2 _ _ _ => 17
    | B_qs_newq _ => 18 | B_qs_run _ _ _ _ _ _ => 19 | B_qs_meas _ _ _ _ => 20
    | B_if1 => 21 | B_send_ok => 22 | B_done => 23
    end.

  Definition v_stage_rank (st : V_stage) : nat :=
    match st with
    | V_recv j => j
    | V_qs_newq 0 => 4 | V_qs_run 0 _ _ _ _ _ => 5 | V_qs_meas 0 _ _ _ => 6
    | V_qs_newq 1 => 7 | V_qs_run 1 _ _ _ _ _ => 8 | V_qs_meas 1 _ _ _ => 9
    | V_recv_b0 => 10 | V_recv_b1 => 11 | V_if0 => 12 | V_send_k0 => 13 | V_send_k1 => 14 | V_recv_ok => 15
    | V_qs_newq 2 => 16 | V_qs_run 2 _ _ _ _ _ => 17 | V_qs_meas 2 _ _ _ => 18
    | V_qs_newq _ => 19 | V_qs_run _ _ _ _ _ _ => 20 | V_qs_meas _ _ _ _ => 21
    | V_if1 => 22 | V_send_env => 23 | V_done => 24
    end.

  Definition b_env_keys_ok (keys : list qubit_reference) (b_st : B_stage) (b_env : list value) : Prop :=
    let g j := nth j keys (match keys with h :: _ => h | nil => proj1_sig (fresh_qubit_reference nil) end) in
    match b_st with
    | B_recv 0 => b_env = nil
    | B_recv 1 => b_env = QVal (g 0) :: nil
    | B_recv 2 => b_env = QVal (g 1) :: QVal (g 0) :: nil
    | B_recv 3 => b_env = QVal (g 2) :: QVal (g 1) :: QVal (g 0) :: nil
    | B_recv _ | B_qs_newq 0 | B_qs_run 0 _ _ _ _ _ | B_qs_meas 0 _ _ _ =>
        b_env = QVal (g 3) :: QVal (g 2) :: QVal (g 1) :: QVal (g 0) :: nil
    | B_qs_newq 1 | B_qs_run 1 _ _ _ _ _ | B_qs_meas 1 _ _ _ =>
        exists qa0, b_env = Primitives.Bool false :: QVal qa0 :: QVal (g 3) :: QVal (g 2) :: QVal (g 1) :: QVal (g 0) :: nil
    | B_if0 | B_send_k0 | B_send_k1 | B_recv_v0 =>
        exists qa1 qa0, b_env = Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 3) :: QVal (g 2) :: QVal (g 1) :: QVal (g 0) :: nil
    | B_recv_v1 =>
        exists qa1 qa0, b_env = QVal (g 4) :: Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 3) :: QVal (g 2) :: QVal (g 1) :: QVal (g 0) :: nil
    | B_qs_newq 2 | B_qs_run 2 _ _ _ _ _ | B_qs_meas 2 _ _ _ =>
        exists qa1 qa0, b_env = QVal (g 6) :: QVal (g 4) :: Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 3) :: QVal (g 2) :: QVal (g 1) :: QVal (g 0) :: nil
    | B_qs_newq _ | B_qs_run _ _ _ _ _ _ | B_qs_meas _ _ _ _ =>
        exists qa2 qa1 qa0, b_env = Primitives.Bool false :: QVal qa2 :: QVal (g 6) :: QVal (g 4) :: Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 3) :: QVal (g 2) :: QVal (g 1) :: QVal (g 0) :: nil
    | B_if1 | B_send_ok | B_done =>
        exists qa3 qa2 qa1 qa0, b_env = Primitives.Bool false :: QVal qa3 :: Primitives.Bool false :: QVal qa2 :: QVal (g 6) :: QVal (g 4) :: Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 3) :: QVal (g 2) :: QVal (g 1) :: QVal (g 0) :: nil
    end.

  Definition v_env_keys_ok (keys : list qubit_reference) (v_st : V_stage) (v_env : list value) : Prop :=
    let g j := nth j keys (match keys with h :: _ => h | nil => proj1_sig (fresh_qubit_reference nil) end) in
    match v_st with
    | V_recv 0 => v_env = nil
    | V_recv 1 => v_env = QVal (g 4) :: nil
    | V_recv 2 => v_env = QVal (g 5) :: QVal (g 4) :: nil
    | V_recv 3 => v_env = QVal (g 6) :: QVal (g 5) :: QVal (g 4) :: nil
    | V_recv _ | V_qs_newq 0 | V_qs_run 0 _ _ _ _ _ | V_qs_meas 0 _ _ _ =>
        v_env = QVal (g 7) :: QVal (g 6) :: QVal (g 5) :: QVal (g 4) :: nil
    | V_qs_newq 1 | V_qs_run 1 _ _ _ _ _ | V_qs_meas 1 _ _ _ =>
        exists qa0, v_env = Primitives.Bool false :: QVal qa0 :: QVal (g 7) :: QVal (g 6) :: QVal (g 5) :: QVal (g 4) :: nil
    | V_recv_b0 =>
        exists qa1 qa0, v_env = Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 7) :: QVal (g 6) :: QVal (g 5) :: QVal (g 4) :: nil
    | V_recv_b1 =>
        exists qa1 qa0, v_env = QVal (g 0) :: Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 7) :: QVal (g 6) :: QVal (g 5) :: QVal (g 4) :: nil
    | V_if0 | V_send_k0 | V_send_k1 | V_recv_ok =>
        exists qa1 qa0, v_env = QVal (g 2) :: QVal (g 0) :: Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 7) :: QVal (g 6) :: QVal (g 5) :: QVal (g 4) :: nil
    | V_qs_newq 2 | V_qs_run 2 _ _ _ _ _ | V_qs_meas 2 _ _ _ =>
        exists qa1 qa0, v_env = Primitives.Bool false :: QVal (g 2) :: QVal (g 0) :: Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 7) :: QVal (g 6) :: QVal (g 5) :: QVal (g 4) :: nil
    | V_qs_newq _ | V_qs_run _ _ _ _ _ _ | V_qs_meas _ _ _ _ =>
        exists qa2 qa1 qa0, v_env = Primitives.Bool false :: QVal qa2 :: Primitives.Bool false :: QVal (g 2) :: QVal (g 0) :: Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 7) :: QVal (g 6) :: QVal (g 5) :: QVal (g 4) :: nil
    | V_if1 | V_send_env | V_done =>
        exists qa3 qa2 qa1 qa0, v_env = Primitives.Bool false :: QVal qa3 :: Primitives.Bool false :: QVal qa2 :: Primitives.Bool false :: QVal (g 2) :: QVal (g 0) :: Primitives.Bool false :: QVal qa1 :: Primitives.Bool false :: QVal qa0 :: QVal (g 7) :: QVal (g 6) :: QVal (g 5) :: QVal (g 4) :: nil
    end.

  Definition kd_rem_qow (s_st : S_stage) : nat :=
    match s_st with S_qow j => 8 - j | S_send j _ => 7 - j | S_done => 0 end.

  Definition kd_inv_at (s_st : S_stage) (qs0 : quantum_state) (k0 k1 : list bool) (sent_ok : bool)
      (rq : nat) (qs : quantum_state) (s : session) : Prop :=
    exists (b_st : B_stage) (v_st : V_stage) (e_st : E_stage)
           (b_env v_env : list value) (slots : list slot_entry)
           (keys : list qubit_reference) (bqs vqs : option active_qs),
      s K.Seller = Some (proc_S k0 k1 s_st) /\
      s K.Buyer = Some (proc_B b_env b_st) /\
      s K.Verif = Some (proc_V v_env v_st) /\
      s Env = Some (proc_E e_st) /\
      (forall pt, pt <> K.Seller -> pt <> K.Buyer -> pt <> K.Verif -> pt <> Env -> s pt = None) /\
      kd_rem_qow s_st = rq /\
      kd_slots_ok qs0 qs slots /\
      kd_qamp qs0 k0 k1 qs slots bqs vqs /\
      NoDup keys /\
      (match s_st with
       | S_qow j => j < 8 /\ length keys = j
       | S_send j q => j < 8 /\ length keys = S j /\ nth_error keys j = Some q
       | S_done => length keys = 8
       end) /\
      b_env_keys_ok keys b_st b_env /\
      v_env_keys_ok keys v_st v_env /\
      (match b_st with
       | B_recv j => j < 4 /\ (match s_st with S_qow j0 | S_send j0 _ => j = j0 | S_done => False end)
       | _ => match s_st with S_qow j0 | S_send j0 _ => 4 <= j0 | S_done => True end
       end) /\
      (match v_st with
       | V_recv j => j < 4 /\ (match s_st with S_qow j0 | S_send j0 _ => 4 + j = j0 \/ (j = 0 /\ j0 < 4) | S_done => False end)
       | _ => match s_st with S_qow j0 | S_send j0 _ => 8 <= j0 | S_done => True end
       end) /\
      (match b_st with
       | B_qs_newq 0 | B_qs_run 0 _ _ _ _ _ | B_qs_meas 0 _ _ _
       | B_qs_newq 1 | B_qs_run 1 _ _ _ _ _ | B_qs_meas 1 _ _ _
       | B_if0 | B_send_k0 => v_stage_rank v_st <= 10
       | B_send_k1 => v_st = V_recv_b1
       | B_recv_v0 => v_st = V_if0 \/ v_st = V_send_k0
       | B_recv_v1 => v_st = V_send_k1
       | B_qs_newq 2 | B_qs_run 2 _ _ _ _ _ | B_qs_meas 2 _ _ _
       | B_qs_newq 3 | B_qs_run 3 _ _ _ _ _ | B_qs_meas 3 _ _ _
       | B_if1 | B_send_ok => v_st = V_recv_ok
       | B_done => v_stage_rank v_st >= 16
       | _ => True
       end) /\
      (match v_st with
       | V_qs_newq 0 | V_qs_run 0 _ _ _ _ _ | V_qs_meas 0 _ _ _
       | V_qs_newq 1 | V_qs_run 1 _ _ _ _ _ | V_qs_meas 1 _ _ _
       | V_recv_b0 => b_stage_rank b_st <= 11
       | V_recv_b1 => b_st = B_send_k1
       | V_if0 | V_send_k0 => b_st = B_recv_v0
       | V_send_k1 => b_st = B_recv_v1
       | V_recv_ok => b_stage_rank b_st >= 15 /\ b_stage_rank b_st <= 22
       | V_qs_newq 2 | V_qs_run 2 _ _ _ _ _ | V_qs_meas 2 _ _ _
       | V_qs_newq 3 | V_qs_run 3 _ _ _ _ _ | V_qs_meas 3 _ _ _
       | V_if1 | V_send_env | V_done => b_st = B_done
       | _ => True
       end) /\
      (if sent_ok then v_st = V_done /\ e_st = E_done else v_st <> V_done /\ e_st = E_wait) /\
      (match b_st with
       | B_qs_newq idx => idx < 4 /\ bqs = None
       | B_qs_run idx qa q1 q2 done rem =>
           idx < 4 /\ rem <> nil /\ done ++ rem = qs_all_ops /\
           bqs = Some (mk_active_qs (qa) (q1) (q2) (B_qs_idx_kb idx) (done)) /\
           In (qa, K.Buyer, KW_Anc K.Buyer) slots /\
           In (q1, K.Buyer, KW_Key (B_qs_idx_kb idx)) slots /\
           In (q2, K.Buyer, KW_Key (B_qs_idx_kb idx)) slots /\
           q1 <> q2 /\
           (if idx =? 0 then q1 = nth 0 keys q1 /\ q2 = nth 1 keys q2
            else if idx =? 1 then q1 = nth 2 keys q1 /\ q2 = nth 3 keys q2
            else if idx =? 2 then q1 = nth 4 keys q1 /\ q2 = nth 1 keys q2
            else q1 = nth 6 keys q1 /\ q2 = nth 3 keys q2)
       | B_qs_meas idx qa q1 q2 =>
           idx < 4 /\
           bqs = Some (mk_active_qs (qa) (q1) (q2) (B_qs_idx_kb idx) (qs_all_ops)) /\
           In (qa, K.Buyer, KW_Anc K.Buyer) slots /\
           In (q1, K.Buyer, KW_Key (B_qs_idx_kb idx)) slots /\
           In (q2, K.Buyer, KW_Key (B_qs_idx_kb idx)) slots /\
           q1 <> q2 /\
           (if idx =? 0 then q1 = nth 0 keys q1 /\ q2 = nth 1 keys q2
            else if idx =? 1 then q1 = nth 2 keys q1 /\ q2 = nth 3 keys q2
            else if idx =? 2 then q1 = nth 4 keys q1 /\ q2 = nth 1 keys q2
            else q1 = nth 6 keys q1 /\ q2 = nth 3 keys q2)
       | _ => bqs = None
       end) /\
      (match v_st with
       | V_qs_newq idx => idx < 4 /\ vqs = None
       | V_qs_run idx qa q1 q2 done rem =>
           idx < 4 /\ rem <> nil /\ done ++ rem = qs_all_ops /\
           vqs = Some (mk_active_qs (qa) (q1) (q2) (V_qs_idx_kb idx) (done)) /\
           In (qa, K.Verif, KW_Anc K.Verif) slots /\
           In (q1, K.Verif, KW_Key (V_qs_idx_kb idx)) slots /\
           In (q2, K.Verif, KW_Key (V_qs_idx_kb idx)) slots /\
           q1 <> q2 /\
           (if idx =? 0 then q1 = nth 4 keys q1 /\ q2 = nth 5 keys q2
            else if idx =? 1 then q1 = nth 6 keys q1 /\ q2 = nth 7 keys q2
            else if idx =? 2 then q1 = nth 0 keys q1 /\ q2 = nth 5 keys q2
            else q1 = nth 2 keys q1 /\ q2 = nth 7 keys q2)
       | V_qs_meas idx qa q1 q2 =>
           idx < 4 /\
           vqs = Some (mk_active_qs (qa) (q1) (q2) (V_qs_idx_kb idx) (qs_all_ops)) /\
           In (qa, K.Verif, KW_Anc K.Verif) slots /\
           In (q1, K.Verif, KW_Key (V_qs_idx_kb idx)) slots /\
           In (q2, K.Verif, KW_Key (V_qs_idx_kb idx)) slots /\
           q1 <> q2 /\
           (if idx =? 0 then q1 = nth 4 keys q1 /\ q2 = nth 5 keys q2
            else if idx =? 1 then q1 = nth 6 keys q1 /\ q2 = nth 7 keys q2
            else if idx =? 2 then q1 = nth 0 keys q1 /\ q2 = nth 5 keys q2
            else q1 = nth 2 keys q1 /\ q2 = nth 7 keys q2)
       | _ => vqs = None
       end) /\
      (match bqs, vqs with
       | Some ba, Some va =>
           aq_qa ba <> aq_qa va /\ aq_qa ba <> aq_q1 va /\ aq_qa ba <> aq_q2 va /\
           aq_q1 ba <> aq_qa va /\ aq_q1 ba <> aq_q1 va /\ aq_q1 ba <> aq_q2 va /\
           aq_q2 ba <> aq_qa va /\ aq_q2 ba <> aq_q1 va /\ aq_q2 ba <> aq_q2 va
       | _, _ => True
       end) /\
      (forall j q, nth_error keys j = Some q ->
         In (q, key_owner j s_st b_st v_st, KW_Key (S_key j)) slots) /\
      (forall q o wk, In (q, o, wk) slots ->
         (exists j, nth_error keys j = Some q /\ o = key_owner j s_st b_st v_st /\ wk = KW_Key (S_key j)) \/
         (exists ba, bqs = Some ba /\ q = aq_qa ba /\ o = K.Buyer /\ wk = KW_Anc K.Buyer) \/
         (exists va, vqs = Some va /\ q = aq_qa va /\ o = K.Verif /\ wk = KW_Anc K.Verif)) /\
      length slots = length keys + (match bqs with Some _ => 1 | None => 0 end) + (match vqs with Some _ => 1 | None => 0 end).

  Definition kd_inv (qs0 : quantum_state) (k0 k1 : list bool) (sent_ok : bool)
      (rq : nat) (qs : quantum_state) (s : session) : Prop :=
    exists s_st, kd_inv_at s_st qs0 k0 k1 sent_ok rq qs s.

  Lemma kd_split_inv : forall (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 P21 P22 P23 : Prop),
    P1 -> P2 -> P3 -> P4 -> P5 -> P6 -> P7 -> P8 -> P9 -> P10 -> P11 -> P12 -> P13 -> P14 -> P15 -> P16 -> P17 -> P18 -> P19 -> P20 -> P21 -> P22 -> P23 ->
    P1 /\ P2 /\ P3 /\ P4 /\ P5 /\ P6 /\ P7 /\ P8 /\ P9 /\ P10 /\ P11 /\ P12 /\ P13 /\ P14 /\ P15 /\ P16 /\ P17 /\ P18 /\ P19 /\ P20 /\ P21 /\ P22 /\ P23.
  Proof. intuition. Qed.

  Lemma nth_error_keys_ne : forall (keys : list qubit_reference) i j qi qj,
    NoDup keys -> i <> j ->
    nth_error keys i = Some qi -> nth_error keys j = Some qj -> qi <> qj.
  Proof.
    intros keys i j qi qj Hnd Hij Hi Hj Heq; subst qj.
    assert (Hi_lt : i < length keys) by (apply nth_error_Some; congruence).
    assert (Hj_lt : j < length keys) by (apply nth_error_Some; congruence).
    rewrite (nth_error_nth' keys qi Hi_lt) in Hi; inversion Hi as [E1].
    rewrite (nth_error_nth' keys qi Hj_lt) in Hj; inversion Hj as [E2].
    apply Hij; exact (proj1 (NoDup_nth keys qi) Hnd i j Hi_lt Hj_lt (eq_trans E1 (eq_sym E2))).
  Qed.

  Lemma b_qs_keys_disjoint : forall keys (Hnd : NoDup keys) b_idx qb1 qb2 va,
    length keys = 8 -> b_idx < 4 ->
    (if b_idx =? 0 then qb1 = nth 0 keys qb1 /\ qb2 = nth 1 keys qb2
     else if b_idx =? 1 then qb1 = nth 2 keys qb1 /\ qb2 = nth 3 keys qb2
     else if b_idx =? 2 then qb1 = nth 4 keys qb1 /\ qb2 = nth 1 keys qb2
     else qb1 = nth 6 keys qb1 /\ qb2 = nth 3 keys qb2) ->
    forall v_idx, v_idx < 4 ->
    (if v_idx =? 0 then aq_q1 va = nth 4 keys (aq_q1 va) /\ aq_q2 va = nth 5 keys (aq_q2 va)
     else if v_idx =? 1 then aq_q1 va = nth 6 keys (aq_q1 va) /\ aq_q2 va = nth 7 keys (aq_q2 va)
     else if v_idx =? 2 then aq_q1 va = nth 0 keys (aq_q1 va) /\ aq_q2 va = nth 5 keys (aq_q2 va)
     else aq_q1 va = nth 2 keys (aq_q1 va) /\ aq_q2 va = nth 7 keys (aq_q2 va)) ->
    ~(b_idx >= 2 /\ v_idx < 2) ->
    ~(b_idx < 2 /\ v_idx >= 2) ->
    qb1 <> aq_q1 va /\ qb1 <> aq_q2 va /\ qb2 <> aq_q1 va /\ qb2 <> aq_q2 va.
  Proof.
    intros keys Hnd b_idx qb1 qb2 va Hlen Hb Hbeq v_idx Hv Hveq Hn1 Hn2.
    assert (Hne : forall i j d1 d2, i < 8 -> j < 8 -> i <> j -> nth i keys d1 <> nth j keys d2).
    { intros i j d1 d2 Hi Hj Hij Heq.
      rewrite (nth_indep keys d1 (nth 0 keys d1)) in Heq by lia.
      rewrite (nth_indep keys d2 (nth 0 keys d1)) in Heq by lia.
      apply Hij; eapply (NoDup_nth keys (nth 0 keys d1)); eauto; lia. }
    do 4 (destruct b_idx as [|b_idx]; [do 4 (destruct v_idx as [|v_idx]; [
      simpl in *; destruct Hbeq as [-> ->]; destruct Hveq as [-> ->];
      try (exfalso; apply Hn1; lia); try (exfalso; apply Hn2; lia);
      repeat split; apply Hne; lia | ]); lia | ]); lia.
  Qed.

  Lemma slot_in_qs_false_of_disj : forall o q,
    (match o with Some a => q <> aq_qa a /\ q <> aq_q1 a /\ q <> aq_q2 a | None => True end) ->
    slot_is_in_qs o q = false.
  Proof.
    intros [a|] q H; simpl; [|reflexivity].
    destruct H as [H1 [H2 H3]].
    destruct (qr_dec q (aq_qa a)); [contradiction|].
    destruct (qr_dec q (aq_q1 a)); [contradiction|].
    destruct (qr_dec q (aq_q2 a)); [contradiction|reflexivity].
  Qed.

  Lemma qs_active_triple_distinct : forall (slots : list slot_entry) qa q1 q2 oa o1 o2 p kb,
    NoDup (map (fun '(q, _, _) => q) slots) ->
    In (qa, oa, KW_Anc p) slots ->
    In (q1, o1, KW_Key kb) slots ->
    In (q2, o2, KW_Key kb) slots ->
    q1 <> q2 ->
    qa <> q1 /\ qa <> q2 /\ q1 <> q2.
  Proof.
    intros slots qa q1 q2 oa o1 o2 p kb Hnd Ha H1 H2 H12.
    apply In_nth_error in Ha as [ia Hia].
    apply In_nth_error in H1 as [i1 Hi1].
    apply In_nth_error in H2 as [i2 Hi2].
    assert (Hne : forall (ss : list slot_entry) i j qi qj oi oj wi wj,
      NoDup (map (fun '(q, _, _) => q) ss) ->
      nth_error ss i = Some (qi, oi, wi) ->
      nth_error ss j = Some (qj, oj, wj) ->
      qi = qj -> i = j /\ wi = wj).
    { induction ss as [|[[qh oh] wh] tl IH]; intros [|i] [|j] qi qj oi oj wi wj Hnd0 H1' H2' Heq; simpl in *; try discriminate.
      - inversion H1'; inversion H2'; subst; auto.
      - inversion Hnd0 as [|? ? Hni _]; subst; inversion H1'; subst.
        exfalso; apply Hni; apply nth_error_In in H2'; apply in_map_iff; exists (qj, oj, wj); auto.
      - inversion Hnd0 as [|? ? Hni _]; subst; inversion H2'; subst.
        exfalso; apply Hni; apply nth_error_In in H1'; apply in_map_iff; exists (qj, oi, wi); auto.
      - inversion Hnd0 as [|? ? _ Hnd']; subst; destruct (IH i j qj qj oi oj wi wj Hnd' H1' H2' eq_refl); auto. }
    repeat split; try exact H12; intro Heq; [destruct (Hne slots ia i1 qa q1 _ _ _ _ Hnd Hia Hi1 Heq) as [_ Hbad] | destruct (Hne slots ia i2 qa q2 _ _ _ _ Hnd Hia Hi2 Heq) as [_ Hbad]]; discriminate.
  Qed.

  Lemma kd_qamp_newq_swap : forall qs0 k0 k1 qs slots bqs vqs,
    kd_qamp qs0 k0 k1 qs slots bqs vqs <-> kd_qamp qs0 k0 k1 qs slots vqs bqs.
  Proof.
    intros; split; (intros [c [Hdim [Hc Hamp]]]; exists c, Hdim; split; [exact Hc|intro g; rewrite Hamp, slot_prod_swap_comm; lca]).
  Qed.

  (* Note: qa is not in slots, so the clean version of slot_prod_toggle_pair takes `In q (map ...)`: *)
  Lemma kd_qamp_newq_any : forall qs0 k0 k1 qs qs' slots qa p q1 q2 o1 o2 kb other
      (Hdim1 : qstate_dim qs' = S (qstate_dim qs)),
    kd_slots_ok qs0 qs slots ->
    kd_qamp qs0 k0 k1 qs slots None other ->
    ~ In qa (map (fun '(q, _, _) => q) slots) ->
    In (q1, o1, KW_Key kb) slots ->
    In (q2, o2, KW_Key kb) slots ->
    q1 <> q2 ->
    slot_is_in_qs other q1 = false ->
    slot_is_in_qs other q2 = false ->
    slot_is_in_qs other qa = false ->
    (forall f, amp (S (qstate_dim qs)) (transport_state_vector Hdim1 (qstate_vec qs')) f =
       if f (qstate_dim qs) then Complex.C0 else amp (qstate_dim qs) (qstate_vec qs) f) ->
    kd_qamp qs0 k0 k1 qs' (slots ++ (qa, p, KW_Anc p) :: nil)
      (Some (mk_active_qs (qa) (q1) (q2) (kb) (nil))) other.
  Proof.
    intros qs0 k0 k1 qs qs' slots qa p q1 q2 o1 o2 kb other Hdim1 [Hdim_s [Hnd_s _]]
      [c [Hdim' [Hc Hamp]]] Hni H1 H2 H12 Hv1 Hv2 Hva Hamp1.
    set (ba := (mk_active_qs (qa) (q1) (q2) (kb) (nil))).
    set (slots' := slots ++ (qa, p, KW_Anc p) :: nil).
    assert (Hdim_s' : qstate_dim qs' = qstate_dim qs0 + length slots') by (unfold slots'; rewrite length_app; simpl; lia).
    apply In_nth_error in H1 as [i1 Hi1]; apply In_nth_error in H2 as [i2 Hi2].
    assert (Hsi1 : slot_idx_opt slots q1 = Some i1) by exact (nth_slot_idx_opt slots i1 q1 o1 _ Hnd_s Hi1).
    assert (Hsi2 : slot_idx_opt slots q2 = Some i2) by exact (nth_slot_idx_opt slots i2 q2 o2 _ Hnd_s Hi2).
    assert (Hsia : slot_idx_opt slots' qa = Some (length slots)).
    { unfold slots'; clear - Hni; revert Hni; induction slots as [|[[qh oh] wh] tl IH]; intro Hni; simpl.
      - destruct (qr_dec qa qa); [reflexivity|contradiction].
      - destruct (qr_dec qa qh) as [->|]; [exfalso; apply Hni; left; reflexivity|].
        rewrite (IH (fun h => Hni (or_intror h))); reflexivity. }
    exists c, Hdim_s'; split; [exact Hc|intro g].
    rewrite (amp_transport_state_vector _ _ Hdim_s').
    rewrite <- (amp_transport_state_vector _ _ Hdim1), Hamp1.
    assert (Hqf_b : qs_factor k0 k1 (qstate_dim qs0) slots' (Some ba) g =
      if g (qstate_dim qs) then Complex.C0
      else ((if kb then Q.qow_state k1 else Q.qow_state k0) (b2n (g (qstate_dim qs0 + i1)%nat)) 0%nat *
            (if kb then Q.qow_state k1 else Q.qow_state k0) (b2n (g (qstate_dim qs0 + i2)%nat)) 0%nat)%C).
    { unfold qs_factor; simpl; rewrite Hsia; unfold slots'; rewrite !slot_idx_opt_app_left by congruence.
      rewrite Hsi1, Hsi2; unfold qs_init_fn; replace (qstate_dim qs0 + length slots) with (qstate_dim qs) by lia; reflexivity. }
    rewrite Hqf_b.
    destruct (g (qstate_dim qs)); [lca|].
    rewrite <- (amp_transport_state_vector _ _ Hdim'), Hamp; simpl; rewrite Cmult_1_r.
    unfold slots'; rewrite slot_prod_app_anc.
    assert (Hqf_v : qs_factor k0 k1 (qstate_dim qs0) (slots ++ (qa, p, KW_Anc p) :: nil) other g =
                    qs_factor k0 k1 (qstate_dim qs0) slots other g).
    { destruct other as [va|]; [|reflexivity]; unfold qs_factor.
      unfold slot_is_in_qs in Hva; simpl in Hva.
      destruct (qr_dec qa (aq_qa va)) as [->|Hn1]; [discriminate|].
      destruct (qr_dec qa (aq_q1 va)) as [->|Hn2]; [discriminate|].
      destruct (qr_dec qa (aq_q2 va)) as [->|Hn3]; [discriminate|].
      assert (Happ : forall ss q, q <> qa -> slot_idx_opt (ss ++ (qa, p, KW_Anc p) :: nil) q = slot_idx_opt ss q).
      { intros ss q Hq; induction ss as [|[[qh oh] wh] tl IH]; simpl.
        - destruct (qr_dec q qa); [contradiction|reflexivity].
        - destruct (qr_dec q qh); [reflexivity | rewrite IH; reflexivity]. }
      rewrite !Happ by congruence; reflexivity. }
    rewrite Hqf_v.
    set (ba_noqa := (mk_active_qs (q1) (q1) (q2) (kb) (nil))).
    assert (Hsp_eq : slot_prod k0 k1 (qstate_dim qs0) slots (Some ba) other g =
                     slot_prod k0 k1 (qstate_dim qs0) slots (Some ba_noqa) other g).
    { apply slot_prod_ext_in_qs; intros q Hq; unfold slot_is_in_qs, ba, ba_noqa; simpl.
      destruct (qr_dec q qa) as [->|]; [contradiction|]; destruct (qr_dec q q1), (qr_dec q q2); reflexivity. }
    rewrite Hsp_eq.
    rewrite (slot_prod_toggle_pair k0 k1 (qstate_dim qs0) slots q1 q2 kb o1 o2 (Some ba_noqa) None other g i1 i2 Hnd_s H12 Hi1 Hi2 eq_refl eq_refl Hv1 Hv2).
    - lca.
    - unfold slot_is_in_qs, ba_noqa; simpl; destruct (qr_dec q1 q1); auto; contradiction.
    - unfold slot_is_in_qs, ba_noqa; simpl; destruct (qr_dec q2 q1), (qr_dec q2 q2); auto; contradiction.
    - intros q Hq1 Hq2; unfold slot_is_in_qs, ba_noqa; simpl.
      destruct (qr_dec q q1); [contradiction|destruct (qr_dec q q2); [contradiction|reflexivity]].
  Qed.

  Lemma kd_qamp_meas_any : forall qs0 k0 k1 qs qs' slots qa p q1 q2 o1 o2 kb other z rem_d cm
      (Hdim_r : qstate_dim qs = S rem_d) (Hdim_r' : qstate_dim qs' = rem_d) ia,
    kd_slots_ok qs0 qs slots ->
    kd_qamp qs0 k0 k1 qs slots
      (Some (mk_active_qs (qa) (q1) (q2) (kb) (qs_all_ops))) other ->
    nth_error slots ia = Some (qa, p, KW_Anc p) ->
    In (q1, o1, KW_Key kb) slots ->
    In (q2, o2, KW_Key kb) slots ->
    q1 <> q2 ->
    slot_is_in_qs other q1 = false ->
    slot_is_in_qs other q2 = false ->
    (match other with Some va => qa <> aq_qa va /\ qa <> aq_q1 va /\ qa <> aq_q2 va /\
                                 q1 <> aq_qa va /\ q1 <> aq_q1 va /\ q1 <> aq_q2 va /\
                                 q2 <> aq_qa va /\ q2 <> aq_q1 va /\ q2 <> aq_q2 va | None => True end) ->
    cm <> Complex.C0 ->
    (exists f, f (qstate_dim qs0 + ia) = z /\ amp (S rem_d) (transport_state_vector Hdim_r (qstate_vec qs)) f <> Complex.C0) ->
    (forall g, amp rem_d (transport_state_vector Hdim_r' (qstate_vec qs')) g =
       (cm * amp (S rem_d) (transport_state_vector Hdim_r (qstate_vec qs)) (ins_bit (qstate_dim qs0 + ia) z g))%C) ->
    z = false /\ kd_qamp qs0 k0 k1 qs' (firstn ia slots ++ skipn (S ia) slots) None other.
  Proof.
    intros qs0 k0 k1 qs qs' slots qa p q1 q2 o1 o2 kb other z rem_d cm Hdim_r Hdim_r' ia
      [Hdim_s [Hnd_s _]] [c [Hdim' [Hc Hamp]]] Hia H1 H2 H12 Hv1 Hv2 Hdisj Hcm Hwit Hamp'.
    set (ba := (mk_active_qs (qa) (q1) (q2) (kb) (qs_all_ops))).
    apply In_nth_error in H1 as [i1 Hi1]; apply In_nth_error in H2 as [i2 Hi2]; unfold slot_entry in *.
    assert (Hsi_a : slot_idx_opt slots qa = Some ia) by exact (nth_slot_idx_opt slots ia qa p _ Hnd_s Hia).
    assert (Hsi_1 : slot_idx_opt slots q1 = Some i1) by exact (nth_slot_idx_opt slots i1 q1 o1 _ Hnd_s Hi1).
    assert (Hsi_2 : slot_idx_opt slots q2 = Some i2) by exact (nth_slot_idx_opt slots i2 q2 o2 _ Hnd_s Hi2).
    assert (Hq_ne : qa <> q1 /\ qa <> q2 /\ q1 <> q2)
      by exact (qs_active_triple_distinct slots qa q1 q2 p o1 o2 p kb Hnd_s (nth_error_In _ _ Hia) (nth_error_In _ _ Hi1) (nth_error_In _ _ Hi2) H12).
    (* First refute z = true using eval_qs_all_ops + Hwit *)
    assert (Hz : z = false).
    { destruct z; [|reflexivity].
      destruct Hwit as [f [Hf Hnz]]; exfalso; apply Hnz.
      rewrite (amp_transport_state_vector _ _ Hdim_r).
      rewrite <- (amp_transport_state_vector _ _ Hdim'), Hamp; unfold qs_factor at 1; cbn [aq_qa aq_q1 aq_q2 aq_kb aq_done]; rewrite Hsi_a, Hsi_1, Hsi_2, eval_qs_all_ops, Hf; lca. }
    subst z; split; [reflexivity|].
    set (slots' := firstn ia slots ++ skipn (S ia) slots).
    assert (Hia_lt : ia < length slots) by (apply nth_error_Some; congruence).
    assert (Hdim_s' : qstate_dim qs' = qstate_dim qs0 + length slots')
      by (unfold slots'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; lia).
    exists (cm * c)%C, Hdim_s'; split; [apply Cmult_neq_0; assumption|intro g].
    rewrite (amp_transport_state_vector _ _ Hdim_s').
    rewrite <- (amp_transport_state_vector _ _ Hdim_r'), Hamp'.
    rewrite (amp_transport_state_vector _ _ Hdim_r).
    rewrite <- (amp_transport_state_vector _ _ Hdim'), Hamp; unfold qs_factor at 1; cbn [aq_qa aq_q1 aq_q2 aq_kb aq_done]; rewrite Hsi_a, Hsi_1, Hsi_2, eval_qs_all_ops, ins_bit_eq.
    assert (Hv0 : amp (qstate_dim qs0) (qstate_vec qs0) (ins_bit (qstate_dim qs0 + ia) false g) = amp (qstate_dim qs0) (qstate_vec qs0) g)
      by (apply amp_ext; intros; apply ins_bit_lt; lia).
    assert (Hsh_w : forall idx, idx <> ia -> ins_bit (qstate_dim qs0 + ia) false g (qstate_dim qs0 + idx) = g (qstate_dim qs0 + shift_wire_index ia idx)).
    { intros idx Hne; unfold shift_wire_index; destruct (Nat.ltb_spec ia idx);
        [rewrite ins_bit_gt by lia; f_equal; lia | rewrite ins_bit_lt by lia; reflexivity]. }
    assert (Hi1_ne : i1 <> ia) by (intro Heq; subst i1; rewrite Hia in Hi1; discriminate).
    assert (Hi2_ne : i2 <> ia) by (intro Heq; subst i2; rewrite Hia in Hi2; discriminate).
    rewrite Hv0, (Hsh_w i1 Hi1_ne), (Hsh_w i2 Hi2_ne).
    assert (Hqf_v : qs_factor k0 k1 (qstate_dim qs0) slots other (ins_bit (qstate_dim qs0 + ia) false g) =
                    qs_factor k0 k1 (qstate_dim qs0) slots' other g).
    { destruct other as [va|]; [|reflexivity]; destruct Hdisj as [H1d [H2d [H3d _]]].
      unfold qs_factor.
      assert (Hnone_rm : forall q, q <> qa -> slot_idx_opt slots q = None -> slot_idx_opt slots' q = None).
      { intros q Hq Hn; destruct (slot_idx_opt slots' q) as [k'|] eqn:Ek'; [|reflexivity].
        destruct (slot_idx_opt_nth slots' q k' Ek') as [ow' [wk' Hn']].
        assert (Hin : In (q, ow', wk') slots)
          by (rewrite (slots_split_at slots ia _ Hia); apply nth_error_In in Hn'; apply in_app_or in Hn' as [Hh|Ht]; apply in_or_app; [left; exact Hh|right; right; exact Ht]).
        apply In_nth_error in Hin as [kx Hkx]; unfold slot_entry in *.
        pose proof (nth_slot_idx_opt slots kx q ow' wk' Hnd_s Hkx) as Hpp3; congruence. }
      destruct (slot_idx_opt slots (aq_qa va)) as [va0|] eqn:E1.
      - destruct (slot_idx_opt slots (aq_q1 va)) as [va1|] eqn:E2.
        + destruct (slot_idx_opt slots (aq_q2 va)) as [va2|] eqn:E3.
          * unfold slots';
            rewrite (slot_idx_opt_remove_lt slots ia qa p _ _ _ Hia E1 ltac:(congruence)),
                    (slot_idx_opt_remove_lt slots ia qa p _ _ _ Hia E2 ltac:(congruence)),
                    (slot_idx_opt_remove_lt slots ia qa p _ _ _ Hia E3 ltac:(congruence)).
            assert (Hne1 : va0 <> ia) by (intro; subst; destruct (slot_idx_opt_nth _ _ _ E1) as [? [? Hn]]; unfold slot_entry in Hn; rewrite Hia in Hn; inversion Hn; congruence).
            assert (Hne2 : va1 <> ia) by (intro; subst; destruct (slot_idx_opt_nth _ _ _ E2) as [? [? Hn]]; unfold slot_entry in Hn; rewrite Hia in Hn; inversion Hn; congruence).
            assert (Hne3 : va2 <> ia) by (intro; subst; destruct (slot_idx_opt_nth _ _ _ E3) as [? [? Hn]]; unfold slot_entry in Hn; rewrite Hia in Hn; inversion Hn; congruence).
            rewrite (Hsh_w va0 Hne1), (Hsh_w va1 Hne2), (Hsh_w va2 Hne3); reflexivity.
          * rewrite (Hnone_rm (aq_q2 va) ltac:(congruence) E3); destruct (slot_idx_opt slots' (aq_qa va)); destruct (slot_idx_opt slots' (aq_q1 va)); reflexivity.
        + rewrite (Hnone_rm (aq_q1 va) ltac:(congruence) E2); destruct (slot_idx_opt slots' (aq_qa va)); reflexivity.
      - rewrite (Hnone_rm (aq_qa va) ltac:(congruence) E1); reflexivity. }
    rewrite Hqf_v; fold ba.
    rewrite (slot_prod_ins_remove k0 k1 (qstate_dim qs0) slots ia qa p (KW_Anc p) (Some ba) other false g Hia Logic.I).
    assert (Hsp_eq : slot_prod k0 k1 (qstate_dim qs0) slots' (Some ba) other g =
                     slot_prod k0 k1 (qstate_dim qs0) slots' (Some (mk_active_qs (q1) (q1) (q2) (kb) (nil))) other g).
    { apply slot_prod_ext_in_qs; intros q Hq; unfold slot_is_in_qs, ba; simpl.
      assert (q <> qa) by (intro; subst; pose proof (nodup_remove_at slots ia _ Hnd_s Hia) as Hpp4;
        rewrite (slots_split_at slots ia _ Hia), map_app in Hnd_s; simpl in Hnd_s;
        exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd_s) (eq_ind _ (fun l => In qa l) Hq _ (map_app _ _ _)))).
      destruct (qr_dec q qa); [contradiction|destruct (qr_dec q q1), (qr_dec q q2); reflexivity]. }
    fold slots'; rewrite Hsp_eq.
    assert (Hnd_s' : NoDup (map (fun '(q, _, _) => q) slots')) by exact (nodup_remove_at slots ia _ Hnd_s Hia).
    assert (Hsi_1' : slot_idx_opt slots' q1 = Some (shift_wire_index ia i1))
      by exact (slot_idx_opt_remove_lt slots ia qa p _ q1 i1 Hia Hsi_1 (fun h => proj1 Hq_ne (eq_sym h))).
    assert (Hsi_2' : slot_idx_opt slots' q2 = Some (shift_wire_index ia i2))
      by exact (slot_idx_opt_remove_lt slots ia qa p _ q2 i2 Hia Hsi_2 (fun h => proj1 (proj2 Hq_ne) (eq_sym h))).
    assert (Huniq : forall (ss : list slot_entry) q oa1 wa1 oa2 wa2,
      NoDup (map (fun '(q', _, _) => q') ss) ->
      In (q, oa1, wa1) ss -> In (q, oa2, wa2) ss -> oa1 = oa2 /\ wa1 = wa2).
    { induction ss as [|[[qh oh] wh] tl IH]; intros q oa1 wa1 oa2 wa2 Hnd0 Ha Hb; simpl in *; [contradiction|].
      inversion Hnd0 as [|? ? Hni Hnd']; subst.
      destruct Ha as [He1|Ha]; destruct Hb as [He2|Hb].
      - inversion He1; inversion He2; subst; auto.
      - inversion He1; subst; exfalso; apply Hni; apply in_map_iff; exists (q, oa2, wa2); auto.
      - inversion He2; subst; exfalso; apply Hni; apply in_map_iff; exists (q, oa1, wa1); auto.
      - exact (IH q oa1 wa1 oa2 wa2 Hnd' Ha Hb). }
    assert (Hn1' : nth_error slots' (shift_wire_index ia i1) = Some (q1, o1, KW_Key kb)).
    { destruct (slot_idx_opt_nth slots' q1 (shift_wire_index ia i1) Hsi_1') as [ox [wx Hnx]].
      assert (Hin : In (q1, ox, wx) slots) by (rewrite (slots_split_at slots ia _ Hia); apply nth_error_In in Hnx; apply in_app_or in Hnx as [?|?]; apply in_or_app; [left; exact H|right; right; exact H]).
      destruct (Huniq slots q1 ox wx o1 (KW_Key kb) Hnd_s Hin (nth_error_In _ _ Hi1)) as [-> ->]; exact Hnx. }
    assert (Hn2' : nth_error slots' (shift_wire_index ia i2) = Some (q2, o2, KW_Key kb)).
    { destruct (slot_idx_opt_nth slots' q2 (shift_wire_index ia i2) Hsi_2') as [ox [wx Hnx]].
      assert (Hin : In (q2, ox, wx) slots) by (rewrite (slots_split_at slots ia _ Hia); apply nth_error_In in Hnx; apply in_app_or in Hnx as [?|?]; apply in_or_app; [left; exact H|right; right; exact H]).
      destruct (Huniq slots q2 ox wx o2 (KW_Key kb) Hnd_s Hin (nth_error_In _ _ Hi2)) as [-> ->]; exact Hnx. }
    rewrite (slot_prod_toggle_pair k0 k1 (qstate_dim qs0) slots' q1 q2 kb o1 o2
      (Some (mk_active_qs (q1) (q1) (q2) (kb) (nil))) None other g
      (shift_wire_index ia i1) (shift_wire_index ia i2) Hnd_s' H12 Hn1' Hn2' eq_refl eq_refl Hv1 Hv2).
    - lca.
    - unfold slot_is_in_qs; simpl; destruct (qr_dec q1 q1); auto; contradiction.
    - unfold slot_is_in_qs; simpl; destruct (qr_dec q2 q1), (qr_dec q2 q2); auto; contradiction.
    - intros q Hq1 Hq2; unfold slot_is_in_qs; simpl; destruct (qr_dec q q1); [contradiction|destruct (qr_dec q q2); [contradiction|reflexivity]].
  Qed.

  (* Main theorem — note: remaining concrete non-QOW step proof follows the exact
     same helper-lemma structure as BCCorrectness / QGTCorrectness! *)
  Lemma kd_qamp_gate_any : forall qs0 k0 k1 qs qs' slots qa p q1 q2 o1 o2 kb done op (rem : list qs_gate) other
      (Hdim1 : qstate_dim qs' = qstate_dim qs) ia i1 i2,
    kd_slots_ok qs0 qs slots ->
    kd_qamp qs0 k0 k1 qs slots
      (Some (mk_active_qs (qa) (q1) (q2) (kb) (done))) other ->
    nth_error slots ia = Some (qa, p, KW_Anc p) ->
    nth_error slots i1 = Some (q1, o1, KW_Key kb) ->
    nth_error slots i2 = Some (q2, o2, KW_Key kb) ->
    q1 <> q2 ->
    (match other with Some va => qa <> aq_qa va /\ qa <> aq_q1 va /\ qa <> aq_q2 va /\
                                 q1 <> aq_qa va /\ q1 <> aq_q1 va /\ q1 <> aq_q2 va /\
                                 q2 <> aq_qa va /\ q2 <> aq_q1 va /\ q2 <> aq_q2 va | None => True end) ->
    (forall g, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g =
       amp (qstate_dim qs)
         (uc_eval (match op with
                   | QG_Ha => @SQIR.H (qstate_dim qs) (qstate_dim qs0 + ia)
                   | QG_Hc => @SQIR.H (qstate_dim qs) (qstate_dim qs0 + i2)
                   | QG_Ta => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + ia)
                   | QG_Tb => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + i1)
                   | QG_Tc => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + i2)
                   | QG_Sb => @SQIR.P (qstate_dim qs) (qstate_dim qs0 + i1)
                   | QG_Sc => @SQIR.P (qstate_dim qs) (qstate_dim qs0 + i2)
                   | QG_CNOT_ab => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + ia) (qstate_dim qs0 + i1)
                   | QG_CNOT_ac => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + ia) (qstate_dim qs0 + i2)
                   | QG_CNOT_bc => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + i1) (qstate_dim qs0 + i2)
                   | QG_CNOT_cb => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + i2) (qstate_dim qs0 + i1)
                   end) × qstate_vec qs) g) ->
    kd_qamp qs0 k0 k1 qs' slots
      (Some (mk_active_qs (qa) (q1) (q2) (kb) (done ++ op :: nil))) other.
  Proof.
    intros qs0 k0 k1 qs qs' slots qa p q1 q2 o1 o2 kb done op rem other Hdim1 ia i1 i2
      [Hdim_s [Hnd_s _]] [c [Hdim' [Hc Hamp]]] Hia Hi1 Hi2 H12 Hdisj Hamp1; unfold slot_entry in *.
    set (ba := (mk_active_qs (qa) (q1) (q2) (kb) (done))).
    set (ba' := (mk_active_qs (qa) (q1) (q2) (kb) (done ++ op :: nil))).
    assert (Hsi_a : slot_idx_opt slots qa = Some ia) by exact (nth_slot_idx_opt slots ia qa p _ Hnd_s Hia).
    assert (Hsi_1 : slot_idx_opt slots q1 = Some i1) by exact (nth_slot_idx_opt slots i1 q1 o1 _ Hnd_s Hi1).
    assert (Hsi_2 : slot_idx_opt slots q2 = Some i2) by exact (nth_slot_idx_opt slots i2 q2 o2 _ Hnd_s Hi2).
    assert (Hlt_a : ia < length slots) by (apply nth_error_Some; congruence).
    assert (Hlt_1 : i1 < length slots) by (apply nth_error_Some; congruence).
    assert (Hlt_2 : i2 < length slots) by (apply nth_error_Some; congruence).
    assert (Hq_ne : qa <> q1 /\ qa <> q2 /\ q1 <> q2)
      by exact (qs_active_triple_distinct slots qa q1 q2 p o1 o2 p kb Hnd_s (nth_error_In _ _ Hia) (nth_error_In _ _ Hi1) (nth_error_In _ _ Hi2) H12).
    assert (Hne_a1 : ia <> i1) by (intro; subst; rewrite Hia in Hi1; inversion Hi1; exact (proj1 Hq_ne H0)).
    assert (Hne_a2 : ia <> i2) by (intro; subst; rewrite Hia in Hi2; inversion Hi2; exact (proj1 (proj2 Hq_ne) H0)).
    assert (Hne_12 : i1 <> i2) by (intro; subst; rewrite Hi1 in Hi2; inversion Hi2; exact (H12 H0)).
    assert (Hdim_s' : qstate_dim qs' = qstate_dim qs0 + length slots) by lia.
    exists c, Hdim_s'; split; [exact Hc|intro g].
    rewrite (amp_transport_state_vector _ _ Hdim_s').
    rewrite <- (amp_transport_state_vector _ _ Hdim1), Hamp1.
    set (rest := fun h => (c * amp (qstate_dim qs0) (qstate_vec qs0) h * slot_prod k0 k1 (qstate_dim qs0) slots (Some ba) other h * qs_factor k0 k1 (qstate_dim qs0) slots other h)%C).
    assert (Hrest_upd : forall idx b0 h,
      idx = ia \/ idx = i1 \/ idx = i2 ->
      rest (upd_bit h (qstate_dim qs0 + idx) b0) = rest h).
    { intros idx b0 h Hidx.
      unfold rest.
      assert (Hv0 : amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit h (qstate_dim qs0 + idx) b0) = amp (qstate_dim qs0) (qstate_vec qs0) h)
        by (apply amp_ext; intros; apply upd_bit_neq; lia).
      assert (Hsp : slot_prod k0 k1 (qstate_dim qs0) slots (Some ba) other (upd_bit h (qstate_dim qs0 + idx) b0) =
                    slot_prod k0 k1 (qstate_dim qs0) slots (Some ba) other h).
      { apply slot_prod_upd_outside; intros k q ow kb' Hk Ein Heq.
        assert (k = idx) by lia; subst k; unfold slot_entry in Hk.
        destruct Hidx as [->|[->| ->]]; [rewrite Hia in Hk; inversion Hk|rewrite Hi1 in Hk; inversion Hk; subst q; unfold slot_is_in_qs, ba in Ein; simpl in Ein; destruct (qr_dec q1 qa); destruct (qr_dec q1 q1); try contradiction; simpl in Ein; discriminate|rewrite Hi2 in Hk; inversion Hk; subst q; unfold slot_is_in_qs, ba in Ein; simpl in Ein; destruct (qr_dec q2 qa); destruct (qr_dec q2 q1); destruct (qr_dec q2 q2); try contradiction; simpl in Ein; discriminate]. }
      assert (Hqf : qs_factor k0 k1 (qstate_dim qs0) slots other (upd_bit h (qstate_dim qs0 + idx) b0) =
                    qs_factor k0 k1 (qstate_dim qs0) slots other h).
      { destruct other as [va|]; [|reflexivity]; destruct Hdisj as [d1 [d2 [d3 [d4 [d5 [d6 [d7 [d8 d9]]]]]]]].
        unfold qs_factor.
        destruct (slot_idx_opt slots (aq_qa va)) as [va0|] eqn:E1; [|reflexivity].
        destruct (slot_idx_opt slots (aq_q1 va)) as [va1|] eqn:E2; [|reflexivity].
        destruct (slot_idx_opt slots (aq_q2 va)) as [va2|] eqn:E3; [|reflexivity].
        assert (Hne_v : forall v_idx qv, slot_idx_opt slots qv = Some v_idx -> qv <> qa -> qv <> q1 -> qv <> q2 -> v_idx <> idx).
        { intros vi qv Evi h1 h2 h3 Heq; subst vi; destruct (slot_idx_opt_nth _ _ _ Evi) as [? [? Hn]]; unfold slot_entry in Hn.
          destruct Hidx as [->|[->| ->]]; [rewrite Hia in Hn; inversion Hn; congruence | rewrite Hi1 in Hn; inversion Hn; congruence | rewrite Hi2 in Hn; inversion Hn; congruence]. }
        rewrite !upd_bit_neq by (pose proof (Hne_v va0 _ E1 (fun h => d1 (eq_sym h)) (fun h => d4 (eq_sym h)) (fun h => d7 (eq_sym h))) as Hpp5;
                                 pose proof (Hne_v va1 _ E2 (fun h => d2 (eq_sym h)) (fun h => d5 (eq_sym h)) (fun h => d8 (eq_sym h))) as Hpp6;
                                 pose proof (Hne_v va2 _ E3 (fun h => d3 (eq_sym h)) (fun h => d6 (eq_sym h)) (fun h => d9 (eq_sym h))) as Hpp7; lia).
        reflexivity. }
      rewrite Hv0, Hsp, Hqf; reflexivity. }
    assert (Hpre : forall h, amp (qstate_dim qs) (qstate_vec qs) h =
      (eval_qs_ops done (qs_init_fn (if kb then Q.qow_state k1 else Q.qow_state k0))
         (h (qstate_dim qs0 + ia)%nat) (h (qstate_dim qs0 + i1)%nat) (h (qstate_dim qs0 + i2)%nat) * rest h)%C).
    { intro h; rewrite <- (amp_transport_state_vector _ _ Hdim'), Hamp.
      unfold qs_factor at 1; cbn [aq_qa aq_q1 aq_q2 aq_kb aq_done]; rewrite Hsi_a, Hsi_1, Hsi_2; unfold rest, ba; lca. }
    pose proof (amp_qs_gate_step (qstate_dim qs) (qstate_vec qs) op
      (qstate_dim qs0 + ia) (qstate_dim qs0 + i1) (qstate_dim qs0 + i2)
      (eval_qs_ops done (qs_init_fn (if kb then Q.qow_state k1 else Q.qow_state k0)))
      rest ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      (fun h b0 => Hrest_upd ia b0 h (or_introl eq_refl))
      (fun h b0 => Hrest_upd i1 b0 h (or_intror (or_introl eq_refl)))
      (fun h b0 => Hrest_upd i2 b0 h (or_intror (or_intror eq_refl)))
      Hpre g) as Hstep_g.
    assert (Hsp_same : slot_prod k0 k1 (qstate_dim qs0) slots (Some ba') other g =
                       slot_prod k0 k1 (qstate_dim qs0) slots (Some ba) other g)
      by (apply slot_prod_ext_in_qs; intros; reflexivity).
    rewrite Hstep_g, Hsp_same; unfold qs_factor at 1; cbn [ba' aq_qa aq_q1 aq_q2 aq_kb aq_done];
      rewrite Hsi_a, Hsi_1, Hsi_2, eval_qs_ops_app; unfold rest; cbn [eval_qs_ops]; lca.
  Qed.

  Lemma kd_inv_post : forall qs0 k0 k1 sent_ok rq qs s,
    kd_inv qs0 k0 k1 sent_ok rq qs s ->
    finished s ->
    sent_ok = true /\
    exists (Hdim : qstate_dim qs = qstate_dim qs0 + 8) (dst_of : nat -> nat),
      (forall k, k < qstate_dim qs0 + 8 -> dst_of k < qstate_dim qs0 + 8) /\
      (forall r owner idx,
         qstate_map qs0 r = Some (owner, idx) ->
         qstate_map qs r = Some (owner, idx) /\ dst_of idx = idx) /\
      @ray_equiv (2 ^ (qstate_dim qs0 + 8)) 1
        (transport_state_vector Hdim (qstate_vec qs))
        (perm_vec dst_of
          (append_qubits_vec (qstate_vec qs0)
            (Q.qow_state k0 :: Q.qow_state k0 :: Q.qow_state k0 :: Q.qow_state k0 ::
             Q.qow_state k1 :: Q.qow_state k1 :: Q.qow_state k1 :: Q.qow_state k1 :: nil))).
  Proof.
    intros qs0 k0 k1 sent_ok rq qs s Hinv Hfin.
    destruct Hinv as [s_st [b_st [v_st [e_st [b_env [v_env [slots [keys [bqs [vqs
      [HS [HE_b [HE_v [HE [Hnone [Hrq [Hok [Hqamp [Hnd_k [Hs_c [Hb_e [Hv_e [Hb_sync [Hv_sync
      [Hbv_sync [Hvb_sync [Hsent [Hb_qs [Hv_qs [Hdisj_bv [Hslot_k [Hslot_inv Hlen_s]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    assert (Hsent_t : sent_ok = true).
    { destruct sent_ok; [reflexivity|].
      destruct Hsent as [_ ->]; destruct (Hfin Env _ HE) as [lz Hp]; pose proof (precongP_nonrec _ _ Hp (proc_E_nonrec E_wait)) as Hbad; discriminate. }
    subst sent_ok; destruct Hsent as [-> ->].
    assert (Hb_done : b_st = B_done).
    { destruct b_st; try reflexivity;
        exfalso; destruct (Hfin K.Buyer _ HE_b) as [lz Hp]; pose proof (precongP_nonrec _ _ Hp (proc_B_nonrec b_env _)) as Hbad;
        simpl in Hbad;
        try (destruct j as [|[|[|[|?]]]]; simpl in Hbad; discriminate);
        try (destruct idx as [|[|[|?]]]; simpl in Hbad; discriminate);
        try (destruct rem as [|op tl]; [simpl in Hbad; discriminate | destruct op; simpl in Hbad; discriminate]);
        discriminate. }
    subst b_st; simpl in Hb_qs, Hv_qs; subst bqs vqs.
    assert (Hs_end : s_st = S_done).
    { destruct s_st as [j|j q|]; [| |reflexivity].
      - destruct Hs_c as [Hj _]; simpl in Hv_sync; exfalso; lia.
      - exfalso; destruct (Hfin K.Seller _ HS) as [lz Hp]; pose proof (precongP_nonrec _ _ Hp ltac:(simpl; discriminate)) as Hbad; discriminate. }
    subst s_st; split; [reflexivity|].
    set (N := qstate_dim qs0).
    assert (Hlen_k : length keys = 8) by exact Hs_c.
    assert (Hlen_slots : length slots = 8) by lia.
    destruct Hok as [Hdim_s [Hnd_s [Hspec [Hnth_s _]]]]; unfold slot_entry in *.
    assert (Hdim : qstate_dim qs = N + 8) by lia.
    assert (Hidx_of : forall j, j < 8 ->
      exists q idx, nth_error keys j = Some q /\ idx < 8 /\
        nth_error slots idx = Some (q, key_owner j S_done B_done V_done, KW_Key (S_key j))).
    { intros j Hj.
      destruct (nth_error keys j) as [q|] eqn:E; [|apply nth_error_None in E; lia].
      pose proof (Hslot_k j q E) as Hin; apply In_nth_error in Hin as [idx Hidx].
      assert (idx < 8) by (assert (idx < length slots) by (apply nth_error_Some; intro Hn; rewrite Hidx in Hn; discriminate); lia).
      exists q, idx; auto. }
    destruct (Hidx_of 0 ltac:(lia)) as [q0 [i0 [Hk0 [Hi0 Hs0]]]].
    destruct (Hidx_of 1 ltac:(lia)) as [q1 [i1 [Hk1 [Hi1 Hs1]]]].
    destruct (Hidx_of 2 ltac:(lia)) as [q2 [i2 [Hk2 [Hi2 Hs2]]]].
    destruct (Hidx_of 3 ltac:(lia)) as [q3 [i3 [Hk3 [Hi3 Hs3]]]].
    destruct (Hidx_of 4 ltac:(lia)) as [q4 [i4 [Hk4 [Hi4 Hs4]]]].
    destruct (Hidx_of 5 ltac:(lia)) as [q5 [i5 [Hk5 [Hi5 Hs5]]]].
    destruct (Hidx_of 6 ltac:(lia)) as [q6 [i6 [Hk6 [Hi6 Hs6]]]].
    destruct (Hidx_of 7 ltac:(lia)) as [q7 [i7 [Hk7 [Hi7 Hs7]]]].
    set (slot_for := fun k => match k with 0 => i0 | 1 => i1 | 2 => i4 | 3 => i5 | 4 => i2 | 5 => i3 | 6 => i6 | _ => i7 end).
    set (dst_of := fun w => if w <? N then w else N + slot_for (w - N)).
    exists Hdim, dst_of.
    split; [intros w Hw; unfold dst_of; destruct (w <? N) eqn:E;
      [apply Nat.ltb_lt in E; lia | apply Nat.ltb_ge in E; destruct (w - N) as [|[|[|[|[|[|[|[|?]]]]]]]]; simpl; lia]|].
    split.
    - intros r ow idx Hr; split; [exact (Hspec r ow idx Hr)|].
      assert (Hlt : idx < N) by exact (quantum_map_lookup_lt qs0 r ow idx Hr).
      unfold dst_of; assert (E : idx <? N = true) by (apply Nat.ltb_lt; exact Hlt); rewrite E; reflexivity.
    - destruct Hqamp as [c [Hdim' [Hc Hamp]]].
      eapply ray_equiv_of_amp with (c := c);
        [apply WF_transport_state_vector; exact (proj1 (proj2_sig (projT2 qs))) | apply perm_vec_wf | exact Hc | intro g].
      rewrite (amp_transport_state_vector _ _ Hdim).
      rewrite <- (amp_transport_state_vector _ _ Hdim'), Hamp; cbn [qs_factor]; rewrite !Cmult_1_r.
      rewrite amp_perm_vec by (intros w Hw; unfold dst_of; destruct (w <? N) eqn:E;
        [apply Nat.ltb_lt in E; lia | apply Nat.ltb_ge in E; destruct (w - N) as [|[|[|[|[|[|[|[|?]]]]]]]]; simpl; lia]).
      rewrite amp_append_qubits_vec_4_4.
      rewrite (amp_ext N (qstate_vec qs0) (fun w => g (dst_of w)) g)
        by (intros w Hw; unfold dst_of; assert (E : w <? N = true) by (apply Nat.ltb_lt; exact Hw); rewrite E; reflexivity).
      assert (Hds : forall k, k < 8 -> dst_of (N + k) = N + slot_for k)
        by (intros k _; unfold dst_of; assert (E : N + k <? N = false) by (apply Nat.ltb_ge; lia); rewrite E; f_equal; f_equal; lia).
      replace (dst_of N) with (dst_of (N + 0)) by (f_equal; lia).
      rewrite (Hds 0 ltac:(lia)), (Hds 1 ltac:(lia)), (Hds 2 ltac:(lia)), (Hds 3 ltac:(lia)),
              (Hds 4 ltac:(lia)), (Hds 5 ltac:(lia)), (Hds 6 ltac:(lia)), (Hds 7 ltac:(lia)); simpl.
      assert (Hidx_ne : forall a b qa qb ia ib,
        a <> b -> nth_error keys a = Some qa -> nth_error keys b = Some qb ->
        nth_error slots ia = Some (qa, key_owner a S_done B_done V_done, KW_Key (S_key a)) ->
        nth_error slots ib = Some (qb, key_owner b S_done B_done V_done, KW_Key (S_key b)) ->
        ia <> ib).
      { intros a b qa qb ia ib Hab Hna Hnb Hsa Hsb Heq; subst ib; rewrite Hsa in Hsb; inversion Hsb; subst qb.
        exact (nth_error_keys_ne keys a b qa qa Hnd_k Hab Hna Hnb eq_refl). }
      assert (Hls_nd : NoDup (i0 :: i1 :: i4 :: i5 :: i2 :: i3 :: i6 :: i7 :: nil)).
      { repeat (apply NoDup_cons; [simpl; intro H; repeat (destruct H as [H|H]); try contradiction;
          match type of H with ?ix = ?iy =>
            match goal with
            | Ha : nth_error slots ix = Some (?qa, key_owner ?a _ _ _, _),
              Hb : nth_error slots iy = Some (?qb, key_owner ?b _ _ _, _),
              Hka : nth_error keys ?a = Some ?qa,
              Hkb : nth_error keys ?b = Some ?qb |- _ =>
                exact (Hidx_ne a b qa qb ix iy ltac:(lia) Hka Hkb Ha Hb H)
            end
          end | ]); apply NoDup_nil. }
      assert (Hbij : forall m, m < 8 -> m = i0 \/ m = i1 \/ m = i2 \/ m = i3 \/ m = i4 \/ m = i5 \/ m = i6 \/ m = i7).
      { intros m Hm; destruct (nth_error slots m) as [[[qm om] wm]|] eqn:Em; [|apply nth_error_None in Em; lia].
        destruct (Hslot_inv qm om wm (nth_error_In _ _ Em)) as [[j [Hkj _]]|[[? [Hbad _]]|[? [Hbad _]]]]; try discriminate.
        assert (j < 8) by (assert (j < length keys) by (apply nth_error_Some; congruence); lia).
        do 8 (destruct j as [|j];
          [match type of Hkj with nth_error keys ?k = Some qm =>
             match goal with
             | H : nth_error keys k = Some ?qk, Hs : nth_error slots ?ix = Some (?qk, _, _) |- _ =>
                 rewrite H in Hkj; inversion Hkj; subst qm;
                 pose proof (nth_slot_idx_opt slots m _ _ _ Hnd_s Em) as Hpp8;
                 pose proof (nth_slot_idx_opt slots ix _ _ _ Hnd_s Hs) as Hpp9;
                 assert (Heqm : m = ix) by congruence; subst m; auto 10
             end
           end | ]); lia. }
      set (fac := fun m => match nth_error slots m with
        | Some (_, _, KW_Key kb) => (if kb then Q.qow_state k1 else Q.qow_state k0) (b2n (g (N + m))) 0%nat
        | _ => Complex.C1 end).
      assert (Hperm : Permutation (seq 0 8) (i0 :: i1 :: i4 :: i5 :: i2 :: i3 :: i6 :: i7 :: nil)).
      { apply NoDup_Permutation; [apply seq_NoDup | exact Hls_nd | intro m; split; intro Hm].
        - apply in_seq in Hm; destruct (Hbij m ltac:(lia)) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; simpl; auto 10.
        - apply in_seq; simpl in Hm; repeat (destruct Hm as [<-|Hm]); try contradiction; lia. }
      assert (Hsp_fold : slot_prod k0 k1 N slots None None g = fold_right (fun m acc => (fac m * acc)%C) Complex.C1 (seq 0 8)).
      { replace (seq 0 8) with (seq 0 (length slots)) by (f_equal; exact Hlen_slots).
        assert (Hgen : forall base (ss : list slot_entry),
          slot_prod k0 k1 base ss None None g =
          fold_right (fun m acc => (match nth_error ss m with
            | Some (_, _, KW_Key kb) => (if kb then Q.qow_state k1 else Q.qow_state k0) (b2n (g (base + m)%nat)) 0%nat
            | _ => Complex.C1 end * acc)%C) Complex.C1 (seq 0 (length ss))).
        { intros base ss; revert base; induction ss as [|[[qh oh] wh] tl IH]; intro base; simpl; [reflexivity|].
          assert (Hfrm : forall (l : list nat) (f : nat -> Complex.C -> Complex.C), fold_right f Complex.C1 (map S l) = fold_right (fun x acc => f (S x) acc) Complex.C1 l)
            by (induction l as [|x xs IHl]; simpl; [reflexivity|intro f; f_equal; exact (IHl f)]).
          rewrite <- seq_shift, Hfrm; simpl; rewrite Nat.add_0_r.
          assert (Hfr : forall (l : list nat) f1 f2, (forall x, In x l -> f1 x = f2 x) ->
            fold_right (fun x acc => (f1 x * acc)%C) Complex.C1 l = fold_right (fun x acc => (f2 x * acc)%C) Complex.C1 l).
          { induction l as [|h t IHl]; intros f1 f2 Hf; simpl; [reflexivity|rewrite (Hf h (or_introl eq_refl)), (IHl f1 f2 (fun x Hx => Hf x (or_intror Hx))); reflexivity]. }
          destruct wh as [kb|p]; simpl; [f_equal|rewrite Cmult_1_l]; rewrite IH; apply Hfr; intros m _;
            replace (base + S m) with (S base + m) by lia; reflexivity. }
        exact (Hgen N slots). }
      assert (Hfold_perm : forall l1 l2, Permutation l1 l2 ->
        fold_right (fun m acc => (fac m * acc)%C) Complex.C1 l1 =
        fold_right (fun m acc => (fac m * acc)%C) Complex.C1 l2).
      { intros l1 l2 Hp; induction Hp; simpl; try reflexivity; try (rewrite IHHp; reflexivity); try lca.
        transitivity (fold_right (fun m acc => (fac m * acc)%C) Complex.C1 l'); assumption. }
      fold N; rewrite Hsp_fold, (Hfold_perm _ _ Hperm); simpl.
      unfold fac; rewrite Hs0, Hs1, Hs4, Hs5, Hs2, Hs3, Hs6, Hs7; simpl.
      try replace (N + 0) with N by lia; lca.
  Qed.

  (** ** 4. Modular Single-Step Preservation & QOW Pull-Forward *)

  Lemma slots_nodup_wk_eq : forall (slots : list slot_entry) q o1 w1 o2 w2,
    NoDup (map (fun '(q', _, _) => q') slots) ->
    In (q, o1, w1) slots -> In (q, o2, w2) slots -> o1 = o2 /\ w1 = w2.
  Proof.
    intros slots q o1 w1 o2 w2 Hnd H1 H2.
    induction slots as [|[[qh oh] wh] tl IH]; simpl in *; [contradiction|].
    inversion Hnd as [|? ? Hni Hnd']; subst.
    destruct H1 as [He1|H1]; destruct H2 as [He2|H2].
    - inversion He1; inversion He2; subst; auto.
    - inversion He1; subst; exfalso; apply Hni; apply in_map_iff; exists (q, o2, w2); auto.
    - inversion He2; subst; exfalso; apply Hni; apply in_map_iff; exists (q, o1, w1); auto.
    - exact (IH Hnd' H1 H2).
  Qed.

  Lemma kd_disj_sym : forall o1 o2,
    (match o1, o2 with
     | Some ba, Some va =>
         aq_qa ba <> aq_qa va /\ aq_qa ba <> aq_q1 va /\ aq_qa ba <> aq_q2 va /\
         aq_q1 ba <> aq_qa va /\ aq_q1 ba <> aq_q1 va /\ aq_q1 ba <> aq_q2 va /\
         aq_q2 ba <> aq_qa va /\ aq_q2 ba <> aq_q1 va /\ aq_q2 ba <> aq_q2 va
     | _, _ => True
     end) ->
    (match o2, o1 with
     | Some va, Some ba =>
         aq_qa va <> aq_qa ba /\ aq_qa va <> aq_q1 ba /\ aq_qa va <> aq_q2 ba /\
         aq_q1 va <> aq_qa ba /\ aq_q1 va <> aq_q1 ba /\ aq_q1 va <> aq_q2 ba /\
         aq_q2 va <> aq_qa ba /\ aq_q2 va <> aq_q1 ba /\ aq_q2 va <> aq_q2 ba
     | _, _ => True
     end).
  Proof.
    intros [ba|] [va|] H; simpl in *; try exact Logic.I.
    intuition congruence.
  Qed.

  Ltac kd_bad_tau :=
    unfold K.P_E, K.P_B, K.P_V, K.QS in *; simpl in *;
    match goal with
    | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_end _) |- _ => exfalso; exact (step_end_inv _ _ _ _ _ _ _ Hp H)
    | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_send _ _ _ _) |- _ => exfalso; exact (step_send_tau_inv _ _ _ _ _ _ _ _ _ _ Hp H)
    | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_recv _ _) |- _ => exfalso; exact (step_recv_tau_inv _ _ _ _ _ _ _ _ Hp H)
    end.

  Ltac kd_bad_tx Hnr :=
    unfold K.P_E, K.P_B, K.P_V, K.QS, K.Seller, K.Buyer, K.Verif, Env in *; simpl in *;
    match goal with
    | H : step (_, _) (Transmit ?p ?p _ _) _ _, H1 : ?s ?p = Some ?P1 |- _ =>
        destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P1 H H1 H1 (Hnr _ _ H1) (Hnr _ _ H1)) as [? [? [? [? ?]]]]; discriminate
    | H : step (_, _) (Transmit ?p1 ?p2 _ _) _ _, H1 : ?s ?p1 = Some ?P1, H2 : ?s ?p2 = Some ?P2 |- _ =>
        destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P2 H H1 H2 (Hnr _ _ H1) (Hnr _ _ H2)) as [? [? [? [? ?]]]]; discriminate
    end.

  Ltac kd_nonrec_goal :=
    intro R;
    repeat match goal with
    | |- run_qs_ops ?ops _ _ _ _ <> _ => is_var ops; destruct ops as [|[] ?]
    | |- run_qs_ops (?o :: _) _ _ _ _ <> _ => is_var o; destruct o
    | |- proc_B _ _ <> _ => apply proc_B_nonrec
    | |- proc_V _ _ <> _ => apply proc_V_nonrec
    | |- proc_E _ <> _ => apply proc_E_nonrec
    | |- match ?x with _ => _ end <> _ => is_var x; destruct x
    end;
    simpl; try discriminate.

  Ltac kd_unf_one Hunf Hnr :=
    rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr);
    [repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption | kd_nonrec_goal].

  Ltac kd_unf_two p1 p2 Hunf Hnr :=
    rewrite (unfoldM_nonrec_eq _ _ Hunf ltac:(intros pt0 P0 Hp0;
      destruct (participant_dec pt0 p1); [subst; rewrite insert_eq in Hp0; inversion Hp0; subst P0; kd_nonrec_goal |
      rewrite insert_neq in Hp0 by congruence;
      destruct (participant_dec pt0 p2); [subst; rewrite insert_eq in Hp0; inversion Hp0; subst P0; kd_nonrec_goal |
      rewrite insert_neq in Hp0 by congruence; exact (Hnr _ _ Hp0)]]));
    repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption.

  Ltac kd_none Hstep Hnone :=
    intros pt H1 H2 H3 H4;
    match type of Hstep with
    | step (_, _) (Tau _) _ _ => eapply step_other_none_tau; [exact Hstep | exact (Hnone pt H1 H2 H3 H4)]
    | step (_, _) (Transmit _ _ _ _) _ _ => eapply step_other_none_tx; [exact Hstep | exact (Hnone pt H1 H2 H3 H4)]
    end.

  Lemma nth_of_nth_error : forall (A : Type) (l : list A) (k : nat) (d x : A),
    nth_error l k = Some x -> nth k l d = x.
  Proof.
    intros A l k d x Hk.
    assert (Hlt : k < length l) by (apply nth_error_Some; congruence).
    rewrite (nth_error_nth' l d Hlt) in Hk; injection Hk as H; exact H.
  Qed.

  Lemma nth_error_of_nth : forall (A : Type) (l : list A) (n : nat) (x : A),
    n < length l -> x = nth n l x -> nth_error l n = Some x.
  Proof.
    intros A l n x Hn Hx.
    rewrite (nth_error_nth' l x Hn), <- Hx; reflexivity.
  Qed.

  Lemma kd_step_tau_buyer : forall qs0 k0 k1 sent_ok rq qs (s : session) (qs' : quantum_state) (s' : session) r1,
    (forall pt P, s pt = Some P -> forall R, P <> p_rec R) ->
    kd_inv qs0 k0 k1 sent_ok rq qs s ->
    step (qs, s) (Tau K.Buyer) (qs', s') r1 ->
    kd_inv qs0 k0 k1 sent_ok rq qs' s'.
  Proof.
    intros qs0 k0 k1 sent_ok rq qs s qs' s' r1 Hnr Hinv Hstep.
    destruct Hinv as [s_st [b_st [v_st [e_st [b_env [v_env [slots [keys [bqs [vqs
      [HS [HB [HV [HE [Hnone [Hrq [Hok [Hqamp [Hnd_k [Hs_c [Hb_e [Hv_e [Hb_sync [Hv_sync
      [Hbv_sync [Hvb_sync [Hsent [Hb_qs [Hv_qs [Hdisj_bv [Hslot_k [Hslot_inv Hlen_s]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct b_st;
      try (destruct Hb_sync as [Hj_lt _]; do 4 (destruct j as [|j]; [simpl in HB; kd_bad_tau | ]); lia);
      try (simpl in HB; kd_bad_tau).
    - (* B_qs_newq idx *)
      destruct Hb_qs as [Hidx ->].
      assert (Hkeys_len : length keys >= (if idx <? 2 then 4 else 8)).
      { destruct idx as [|[|[|[|?]]]]; try lia; simpl in *.
        - destruct s_st; simpl in Hb_sync, Hs_c; intuition lia.
        - destruct s_st; simpl in Hb_sync, Hs_c; intuition lia.
        - subst v_st; destruct s_st; simpl in Hv_sync, Hs_c; intuition lia.
        - subst v_st; destruct s_st; simpl in Hv_sync, Hs_c; intuition lia. }
      assert (Hget : forall k, k < length keys -> exists qk, nth_error keys k = Some qk /\ nth k keys qk = qk).
      { intros k Hk; destruct (nth_error keys k) as [qk|] eqn:E; [exists qk; split; [reflexivity|]; rewrite (nth_error_nth' keys qk Hk) in E; injection E as H0; exact H0 | apply nth_error_None in E; lia]. }
      assert (Hqpair : exists q1 q2,
        let '(i1, i2) := B_qs_vars idx in
        nth_error b_env i1 = Some (QVal q1) /\ nth_error b_env i2 = Some (QVal q2) /\
        q1 <> q2 /\
        In (q1, K.Buyer, KW_Key (B_qs_idx_kb idx)) slots /\
        In (q2, K.Buyer, KW_Key (B_qs_idx_kb idx)) slots /\
        (if idx =? 0 then q1 = nth 0 keys q1 /\ q2 = nth 1 keys q2
         else if idx =? 1 then q1 = nth 2 keys q1 /\ q2 = nth 3 keys q2
         else if idx =? 2 then q1 = nth 4 keys q1 /\ q2 = nth 1 keys q2
         else q1 = nth 6 keys q1 /\ q2 = nth 3 keys q2) /\
        slot_is_in_qs vqs q1 = false /\ slot_is_in_qs vqs q2 = false).
      { assert (Hown_b : forall k qk, nth_error keys k = Some qk ->
          ((idx = 0 /\ (k = 0 \/ k = 1)) \/ (idx = 1 /\ (k = 2 \/ k = 3)) \/
           (idx = 2 /\ (k = 4 \/ k = 1)) \/ (idx = 3 /\ (k = 6 \/ k = 3))) ->
          In (qk, K.Buyer, KW_Key (B_qs_idx_kb idx)) slots).
        { intros k qk Hk Hc; pose proof (Hslot_k k qk Hk) as Hs.
          destruct Hc as [[-> [->| ->]]|[[-> [->| ->]]|[[-> [->| ->]]|[-> [->| ->]]]]];
            unfold key_owner, B_qs_idx_kb, S_key in *; simpl in *;
            [ destruct s_st as [j0|j0 ?|]; simpl in Hb_sync; try (replace (0 <? j0) with true in Hs by (symmetry; apply Nat.ltb_lt; lia); simpl in Hs); exact Hs
            | destruct s_st as [j0|j0 ?|]; simpl in Hb_sync; try (replace (1 <? j0) with true in Hs by (symmetry; apply Nat.ltb_lt; lia); simpl in Hs); exact Hs
            | destruct s_st as [j0|j0 ?|]; simpl in Hb_sync; try (replace (2 <? j0) with true in Hs by (symmetry; apply Nat.ltb_lt; lia); simpl in Hs); exact Hs
            | destruct s_st as [j0|j0 ?|]; simpl in Hb_sync; try (replace (3 <? j0) with true in Hs by (symmetry; apply Nat.ltb_lt; lia); simpl in Hs); exact Hs
            | subst v_st; destruct s_st as [j0|j0 ?|]; simpl in Hv_sync, Hs_c; try (destruct Hs_c; lia); exact Hs
            | subst v_st; destruct s_st as [j0|j0 ?|]; simpl in Hv_sync, Hs_c; try (destruct Hs_c; lia); exact Hs
            | subst v_st; destruct s_st as [j0|j0 ?|]; simpl in Hv_sync, Hs_c; try (destruct Hs_c; lia); exact Hs
            | subst v_st; destruct s_st as [j0|j0 ?|]; simpl in Hv_sync, Hs_c; try (destruct Hs_c; lia); exact Hs ]. }
        assert (Hvn : forall k qk, nth_error keys k = Some qk ->
          ((idx = 0 /\ (k = 0 \/ k = 1)) \/ (idx = 1 /\ (k = 2 \/ k = 3)) \/
           (idx = 2 /\ (k = 4 \/ k = 1)) \/ (idx = 3 /\ (k = 6 \/ k = 3))) ->
          slot_is_in_qs vqs qk = false).
        { intros k qk Hk Hc.
          assert (Hk_bound : idx < 2 -> k < 4)
            by (destruct Hc as [[-> [->| ->]]|[[-> [->| ->]]|[[-> [->| ->]]|[-> [->| ->]]]]]; lia).
          apply slot_in_qs_false_of_disj.
          destruct v_st as [| | idx0 qa0 qv1 qv2 done0 rem0 | idx0 qa0 qv1 qv2 | | | | | | | | | ];
            try (simpl in Hv_qs; first [rewrite Hv_qs | rewrite (proj2 Hv_qs)]; exact Logic.I).
          - destruct Hv_qs as [Hidx0 [_ [_ [-> [Hin_a [_ [_ [_ Hvp]]]]]]]]; simpl.
            assert (Hidx_lt2 : idx < 2) by (destruct idx as [|[|[|[|?]]]]; simpl in Hbv_sync; try lia; discriminate).
            pose proof (Hk_bound Hidx_lt2) as Hk_lt4.
            assert (Hidx0_lt2 : idx0 < 2) by (destruct idx as [|[|[|[|?]]]]; destruct idx0 as [|[|[|[|?]]]]; simpl in Hbv_sync; try discriminate; lia).
            assert (Hlen8 : length keys = 8) by (destruct s_st as [j0|j0 ?|]; simpl in Hv_sync, Hs_c; try (destruct Hs_c; lia); exact Hs_c).
            split; [intro Heq; rewrite Heq in Hk; destruct (slots_nodup_wk_eq slots qa0 _ _ _ _ (proj1 (proj2 Hok)) Hin_a (Hslot_k k qa0 Hk)) as [_ Hbad]; discriminate |].
            destruct idx0 as [|[|?]];
              [ cbv beta iota delta [Nat.eqb] in Hvp; destruct Hvp as [Eq1 Eq2]; split;
                [ exact (nth_error_keys_ne keys k 4 qk qv1 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 4 qv1 ltac:(lia) Eq1))
                | exact (nth_error_keys_ne keys k 5 qk qv2 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 5 qv2 ltac:(lia) Eq2)) ]
              | cbv beta iota delta [Nat.eqb] in Hvp; destruct Hvp as [Eq1 Eq2]; split;
                [ exact (nth_error_keys_ne keys k 6 qk qv1 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 6 qv1 ltac:(lia) Eq1))
                | exact (nth_error_keys_ne keys k 7 qk qv2 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 7 qv2 ltac:(lia) Eq2)) ]
              | lia ].
          - destruct Hv_qs as [Hidx0 [-> [Hin_a [_ [_ [_ Hvp]]]]]]; simpl.
            assert (Hidx_lt2 : idx < 2) by (destruct idx as [|[|[|[|?]]]]; simpl in Hbv_sync; try lia; discriminate).
            pose proof (Hk_bound Hidx_lt2) as Hk_lt4.
            assert (Hidx0_lt2 : idx0 < 2) by (destruct idx as [|[|[|[|?]]]]; destruct idx0 as [|[|[|[|?]]]]; simpl in Hbv_sync; try discriminate; lia).
            assert (Hlen8 : length keys = 8) by (destruct s_st as [j0|j0 ?|]; simpl in Hv_sync, Hs_c; try (destruct Hs_c; lia); exact Hs_c).
            split; [intro Heq; rewrite Heq in Hk; destruct (slots_nodup_wk_eq slots qa0 _ _ _ _ (proj1 (proj2 Hok)) Hin_a (Hslot_k k qa0 Hk)) as [_ Hbad]; discriminate |].
            destruct idx0 as [|[|?]];
              [ cbv beta iota delta [Nat.eqb] in Hvp; destruct Hvp as [Eq1 Eq2]; split;
                [ exact (nth_error_keys_ne keys k 4 qk qv1 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 4 qv1 ltac:(lia) Eq1))
                | exact (nth_error_keys_ne keys k 5 qk qv2 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 5 qv2 ltac:(lia) Eq2)) ]
              | cbv beta iota delta [Nat.eqb] in Hvp; destruct Hvp as [Eq1 Eq2]; split;
                [ exact (nth_error_keys_ne keys k 6 qk qv1 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 6 qv1 ltac:(lia) Eq1))
                | exact (nth_error_keys_ne keys k 7 qk qv2 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 7 qv2 ltac:(lia) Eq2)) ]
              | lia ]. }
        (* Concrete extraction per idx *)
        destruct idx as [|[|[|[|?]]]]; try lia;
          unfold b_env_keys_ok, B_qs_vars in Hb_e |- *; simpl in Hkeys_len.
        - subst b_env; destruct (Hget 0 ltac:(lia)) as [qa' [Hka Hna]]; destruct (Hget 1 ltac:(lia)) as [qb' [Hkb Hnb]];
          exists qa', qb'; repeat split;
            [ cbn [nth_error]; rewrite (nth_of_nth_error _ keys 0 _ qa' Hka); reflexivity
            | cbn [nth_error]; rewrite (nth_of_nth_error _ keys 1 _ qb' Hkb); reflexivity
            | eapply nth_error_keys_ne; [exact Hnd_k | | exact Hka | exact Hkb]; lia
            | eapply Hown_b; [exact Hka | auto 10]
            | eapply Hown_b; [exact Hkb | auto 10]
            | symmetry; exact Hna
            | symmetry; exact Hnb
            | eapply Hvn; [exact Hka | auto 10]
            | eapply Hvn; [exact Hkb | auto 10] ].
        - destruct Hb_e as [qa0 Hb_e]; subst b_env;
          destruct (Hget 2 ltac:(lia)) as [qa' [Hka Hna]]; destruct (Hget 3 ltac:(lia)) as [qb' [Hkb Hnb]];
          exists qa', qb'; repeat split;
            [ cbn [nth_error]; rewrite (nth_of_nth_error _ keys 2 _ qa' Hka); reflexivity
            | cbn [nth_error]; rewrite (nth_of_nth_error _ keys 3 _ qb' Hkb); reflexivity
            | eapply nth_error_keys_ne; [exact Hnd_k | | exact Hka | exact Hkb]; lia
            | eapply Hown_b; [exact Hka | auto 10]
            | eapply Hown_b; [exact Hkb | auto 10]
            | symmetry; exact Hna
            | symmetry; exact Hnb
            | eapply Hvn; [exact Hka | auto 10]
            | eapply Hvn; [exact Hkb | auto 10] ].
        - destruct Hb_e as [qa1 [qa0 Hb_e]]; subst b_env;
          destruct (Hget 4 ltac:(lia)) as [qa' [Hka Hna]]; destruct (Hget 1 ltac:(lia)) as [qb' [Hkb Hnb]];
          exists qa', qb'; repeat split;
            [ cbn [nth_error]; rewrite (nth_of_nth_error _ keys 4 _ qa' Hka); reflexivity
            | cbn [nth_error]; rewrite (nth_of_nth_error _ keys 1 _ qb' Hkb); reflexivity
            | eapply nth_error_keys_ne; [exact Hnd_k | | exact Hka | exact Hkb]; lia
            | eapply Hown_b; [exact Hka | auto 10]
            | eapply Hown_b; [exact Hkb | auto 10]
            | symmetry; exact Hna
            | symmetry; exact Hnb
            | eapply Hvn; [exact Hka | auto 10]
            | eapply Hvn; [exact Hkb | auto 10] ].
        - destruct Hb_e as [qa2 [qa1 [qa0 Hb_e]]]; subst b_env;
          destruct (Hget 6 ltac:(lia)) as [qa' [Hka Hna]]; destruct (Hget 3 ltac:(lia)) as [qb' [Hkb Hnb]];
          exists qa', qb'; repeat split;
            [ cbn [nth_error]; rewrite (nth_of_nth_error _ keys 6 _ qa' Hka); reflexivity
            | cbn [nth_error]; rewrite (nth_of_nth_error _ keys 3 _ qb' Hkb); reflexivity
            | eapply nth_error_keys_ne; [exact Hnd_k | | exact Hka | exact Hkb]; lia
            | eapply Hown_b; [exact Hka | auto 10]
            | eapply Hown_b; [exact Hkb | auto 10]
            | symmetry; exact Hna
            | symmetry; exact Hnb
            | eapply Hvn; [exact Hka | auto 10]
            | eapply Hvn; [exact Hkb | auto 10] ]. }
      destruct (B_qs_vars idx) as [i1 i2] eqn:Ebv.
      destruct Hqpair as [q1 [q2 [Hnb1 [Hnb2 [H12 [Hin1 [Hin2 [Hidx_k [Hv1 Hv2]]]]]]]]].
      replace (proc_B b_env (B_qs_newq idx))
        with (p_newq (subst_env_proc b_env 1 (H (Var 0) (CSWAP (Var 0) (Var (S i1)) (Var (S i2)) (H (Var 0) (p_measure (Var 0) (B_tail_after_qs idx))))))) in HB
        by (cbn [proc_B]; rewrite Ebv; unfold K.QS; cbn [incr_free_expression Nat.leb]; rewrite !Nat.add_1_r; reflexivity).
      destruct (step_newq_amp qs s K.Buyer _ qs' s' r1 HB Hstep)
        as [qa [Hfresh [Hdim1 [Hqa_lk [Hneq1 [Hamp1 [Hunf _]]]]]]].
      rewrite subst_proc_val_comm in Hunf.
      rewrite (subst_env_proc_qs_body qa b_env i1 i2 q1 q2 (B_tail_after_qs idx) Hnb1 Hnb2) in Hunf.
      set (slots' := slots ++ (qa, K.Buyer, KW_Anc K.Buyer) :: nil).
      set (ba' := (mk_active_qs (qa) (q1) (q2) (B_qs_idx_kb idx) (nil))).
      destruct (slots_newq_ok qs0 qs qs' slots K.Buyer qa (KW_Anc K.Buyer) Hok Hfresh Hdim1 Hqa_lk Hneq1)
        as [Hok' [_ Hni_qa]].
      exists s_st, (B_qs_run idx qa q1 q2 nil qs_all_ops), v_st, e_st, b_env, v_env, slots', keys, (Some ba'), vqs.
      apply kd_split_inv;
        [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr
        | kd_none Hstep Hnone | exact Hrq | exact Hok'
        | exact (kd_qamp_newq_any qs0 k0 k1 qs qs' slots qa K.Buyer q1 q2 K.Buyer K.Buyer (B_qs_idx_kb idx) vqs Hdim1 Hok Hqamp Hni_qa Hin1 Hin2 H12 Hv1 Hv2 (ltac:(destruct v_st; simpl in Hv_qs; try (destruct Hv_qs as [_ ->]; reflexivity); try (subst vqs; reflexivity); repeat match goal with H : _ /\ _ |- _ => destruct H end; subst vqs; unfold slot_is_in_qs; simpl; repeat match goal with H : In (?x, ?o, ?wk) slots |- context[qr_dec qa ?x] => destruct (qr_dec qa x) as [Heq|]; [exfalso; apply Hni_qa; subst qa; apply in_map_iff; exists (x, o, wk); split; [reflexivity | exact H] |] end; reflexivity)) Hamp1)
        | exact Hnd_k | exact Hs_c
        | destruct idx as [|[|[|?]]]; exact Hb_e
        | exact Hv_e
        | destruct idx as [|[|[|?]]]; exact Hb_sync
        | exact Hv_sync
        | destruct idx as [|[|[|?]]]; exact Hbv_sync
        | destruct v_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | | ]; simpl in Hvb_sync |- *; try exact Hvb_sync; destruct idx as [|[|[|[|?]]]]; try lia; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hvb_sync |- *; try lia; try discriminate; try exact Logic.I
        | exact Hsent
        | repeat split; try assumption; try reflexivity; try (unfold qs_all_ops; discriminate); try (unfold slots'; apply in_or_app; first [left; assumption | right; left; reflexivity])
        | destruct v_st; try exact Hv_qs; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; try assumption; try (unfold slots'; apply in_or_app; left; assumption)
        | destruct vqs as [va|]; [|exact Logic.I];
          assert (Hva_ne : forall r ow wk, In (r, ow, wk) slots -> qa <> r)
            by (intros r ow wk Hr ->; apply Hni_qa; apply in_map_iff; exists (r, ow, wk); auto);
          destruct v_st as [| | idx0 qa0 qv1 qv2 done0 rem0 | idx0 qa0 qv1 qv2 | | | | | | | | | ];
            simpl in Hv_qs; try (destruct Hv_qs as [_ Hbad]; discriminate); try discriminate;
            [ destruct Hv_qs as [Hidx0 [_ [_ [Hva [Hin_va [Hin_v1 [Hin_v2 [_ Hvp]]]]]]]]
            | destruct Hv_qs as [Hidx0 [Hva [Hin_va [Hin_v1 [Hin_v2 [_ Hvp]]]]]] ];
            (injection Hva as ->; simpl;
             assert (Hlen8 : length keys = 8) by (destruct s_st; simpl in Hv_sync, Hs_c; try (destruct Hs_c; lia); exact Hs_c);
             assert (Hdj : q1 <> qv1 /\ q1 <> qv2 /\ q2 <> qv1 /\ q2 <> qv2)
               by (eapply (b_qs_keys_disjoint keys Hnd_k idx q1 q2 (mk_active_qs qa0 qv1 qv2 false nil));
                   try eassumption;
                   destruct idx as [|[|[|[|?]]]]; destruct idx0 as [|[|[|[|?]]]]; simpl in Hbv_sync, Hvb_sync; try discriminate; lia);
             repeat split;
               [ exact (Hva_ne _ _ _ Hin_va)
               | exact (Hva_ne _ _ _ Hin_v1)
               | exact (Hva_ne _ _ _ Hin_v2)
               | intro Heq; subst q1; destruct (slots_nodup_wk_eq slots qa0 _ _ _ _ (proj1 (proj2 Hok)) Hin_va Hin1) as [_ Hbad]; discriminate
               | exact (proj1 Hdj)
               | exact (proj1 (proj2 Hdj))
               | intro Heq; subst q2; destruct (slots_nodup_wk_eq slots qa0 _ _ _ _ (proj1 (proj2 Hok)) Hin_va Hin2) as [_ Hbad]; discriminate
               | exact (proj1 (proj2 (proj2 Hdj)))
               | exact (proj2 (proj2 (proj2 Hdj))) ])
        | intros k q Hk; rewrite (proj1 (key_owner_B_qs_step k s_st idx qa q1 q2 nil qs_all_ops v_st)); unfold slots'; apply in_or_app; left; exact (Hslot_k k q Hk)
        | intros q o wk Hin; unfold slots' in Hin; apply in_app_or in Hin as [Hold|[Heq|[]]];
            [destruct (Hslot_inv q o wk Hold) as [[j [Hj [Ho Hw]]]|[[? [Hbad _]]|Hva]]; [left; exists j; split; [exact Hj | split; [rewrite Ho; symmetry; exact (proj1 (key_owner_B_qs_step j s_st idx qa q1 q2 nil qs_all_ops v_st)) | exact Hw]] | discriminate | right; right; exact Hva]
            |inversion Heq; right; left; exists ba'; auto]
        | unfold slots'; rewrite length_app; simpl; lia].
    - (* B_qs_run *)
      destruct Hb_qs as [Hidx [Hrem_ne [Hops [-> [Hin_a [Hin_1 [Hin_2 [H12 Hidx_k]]]]]]]].
      destruct rem as [|op rem']; [exfalso; exact (Hrem_ne eq_refl)|].
      apply In_nth_error in Hin_a as [ia Hia].
      apply In_nth_error in Hin_1 as [i1 Hi1].
      apply In_nth_error in Hin_2 as [i2 Hi2].
      pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) ia qa K.Buyer _ Hia)) as Hqa_lk.
      pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) i1 q1 K.Buyer _ Hi1)) as Hq1_lk.
      pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) i2 q2 K.Buyer _ Hi2)) as Hq2_lk.
      assert (Hstep_g : exists (Hdim1 : qstate_dim qs' = qstate_dim qs),
        qstate_map qs' = qstate_map qs /\
        (forall g, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g =
           amp (qstate_dim qs)
             (uc_eval (match op with
                       | QG_Ha => @SQIR.H (qstate_dim qs) (qstate_dim qs0 + ia)
                       | QG_Hc => @SQIR.H (qstate_dim qs) (qstate_dim qs0 + i2)
                       | QG_Ta => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + ia)
                       | QG_Tb => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + i1)
                       | QG_Tc => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + i2)
                       | QG_Sb => @SQIR.P (qstate_dim qs) (qstate_dim qs0 + i1)
                       | QG_Sc => @SQIR.P (qstate_dim qs) (qstate_dim qs0 + i2)
                       | QG_CNOT_ab => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + ia) (qstate_dim qs0 + i1)
                       | QG_CNOT_ac => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + ia) (qstate_dim qs0 + i2)
                       | QG_CNOT_bc => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + i1) (qstate_dim qs0 + i2)
                       | QG_CNOT_cb => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + i2) (qstate_dim qs0 + i1)
                       end) × qstate_vec qs) g) /\
        unfoldM (insert s K.Buyer (run_qs_ops rem' qa q1 q2 (p_measure (Val (QVal qa)) (subst_env_proc (QVal qa :: b_env) 1 (B_tail_after_qs idx))))) s').
      { destruct op; simpl in HB;
          first [destruct (step_unitary_1_amp qs s K.Buyer _ _ _ qs' s' r1 K.Buyer _ HB ltac:(eassumption) Hstep) as [Hd [_ [Hm [Ha [Hu _]]]]]; exists Hd; repeat split; assumption
                |destruct (step_unitary_2_amp qs s K.Buyer _ _ _ _ qs' s' r1 K.Buyer _ K.Buyer _ HB ltac:(eassumption) ltac:(eassumption) Hstep) as [Hd [_ [_ [_ [_ [Hm [Ha [Hu _]]]]]]]]; exists Hd; repeat split; assumption]. }
      destruct Hstep_g as [Hdim1 [Hmap1 [Hamp1 Hunf]]].
      assert (Hqamp' := kd_qamp_gate_any qs0 k0 k1 qs qs' slots qa K.Buyer q1 q2 K.Buyer K.Buyer (B_qs_idx_kb idx) done op rem' vqs Hdim1 ia i1 i2 Hok Hqamp Hia Hi1 Hi2 H12 Hdisj_bv Hamp1).
      assert (Hok' : kd_slots_ok qs0 qs' slots) by (destruct Hok as [a1 [a2 [a3 [a4 a5]]]]; unfold kd_slots_ok; rewrite Hdim1, Hmap1; exact (conj a1 (conj a2 (conj a3 (conj a4 a5))))).
      set (ba' := (mk_active_qs (qa) (q1) (q2) (B_qs_idx_kb idx) (done ++ op :: nil))).
      destruct rem' as [|op2 rem2].
      + exists s_st, (B_qs_meas idx qa q1 q2), v_st, e_st, b_env, v_env, slots, keys, (Some ba'), vqs.
        apply kd_split_inv;
          [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr
          | kd_none Hstep Hnone | exact Hrq | exact Hok' | exact Hqamp' | exact Hnd_k | exact Hs_c
          | destruct idx as [|[|[|?]]]; exact Hb_e | exact Hv_e | destruct idx as [|[|[|?]]]; exact Hb_sync | exact Hv_sync
          | destruct idx as [|[|[|?]]]; exact Hbv_sync
          | destruct v_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | | ]; simpl in Hvb_sync |- *; try exact Hvb_sync; destruct idx as [|[|[|[|?]]]]; try lia; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hvb_sync |- *; try lia; try discriminate; try exact Logic.I
          | exact Hsent
          | repeat split; try assumption; try (unfold ba'; rewrite Hops; reflexivity); try (exact (nth_error_In _ _ Hia)); try (exact (nth_error_In _ _ Hi1)); try (exact (nth_error_In _ _ Hi2)); exact Hidx_k
          | exact Hv_qs | exact Hdisj_bv
          | intros k q Hk; rewrite (proj2 (key_owner_B_qs_step k s_st idx qa q1 q2 nil nil v_st)), <- (proj1 (key_owner_B_qs_step k s_st idx qa q1 q2 done (op :: nil) v_st)); exact (Hslot_k k q Hk)
          | intros q o wk Hq; destruct (Hslot_inv q o wk Hq) as [[j [Hj [Ho Hw]]]|[[bx [Heq [Hq_eq [Ho_eq Hw_eq]]]]|]]; [left; exists j; split; [exact Hj | split; [rewrite Ho, (proj1 (key_owner_B_qs_step j s_st idx qa q1 q2 done (op :: nil) v_st)), <- (proj2 (key_owner_B_qs_step j s_st idx qa q1 q2 nil nil v_st)); reflexivity | exact Hw]] | inversion Heq as [Hbx]; subst bx; simpl in Hq_eq; right; left; exists ba'; rewrite Hq_eq, Ho_eq, Hw_eq; repeat split; reflexivity | right; right; auto]
          | exact Hlen_s].
      + exists s_st, (B_qs_run idx qa q1 q2 (done ++ op :: nil) (op2 :: rem2)), v_st, e_st, b_env, v_env, slots, keys, (Some ba'), vqs.
        apply kd_split_inv;
          [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr
          | kd_none Hstep Hnone | exact Hrq | exact Hok' | exact Hqamp' | exact Hnd_k | exact Hs_c
          | destruct idx as [|[|[|?]]]; exact Hb_e | exact Hv_e | destruct idx as [|[|[|?]]]; exact Hb_sync | exact Hv_sync
          | destruct idx as [|[|[|?]]]; exact Hbv_sync
          | destruct v_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | | ]; simpl in Hvb_sync |- *; try exact Hvb_sync; destruct idx as [|[|[|[|?]]]]; try lia; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hvb_sync |- *; try lia; try discriminate; try exact Logic.I
          | exact Hsent
          | repeat split; try assumption; try reflexivity; try discriminate; try (rewrite <- app_assoc; exact Hops); try (exact (nth_error_In _ _ Hia)); try (exact (nth_error_In _ _ Hi1)); try (exact (nth_error_In _ _ Hi2)); exact Hidx_k
          | exact Hv_qs | exact Hdisj_bv
          | intros k q Hk; rewrite (proj1 (key_owner_B_qs_step k s_st idx qa q1 q2 (done ++ op :: nil) (op2 :: rem2) v_st)), <- (proj1 (key_owner_B_qs_step k s_st idx qa q1 q2 done (op :: op2 :: rem2) v_st)); exact (Hslot_k k q Hk)
          | intros q o wk Hq; destruct (Hslot_inv q o wk Hq) as [[j [Hj [Ho Hw]]]|[[bx [Heq [Hq_eq [Ho_eq Hw_eq]]]]|]]; [left; exists j; split; [exact Hj | split; [rewrite Ho, (proj1 (key_owner_B_qs_step j s_st idx qa q1 q2 done (op :: op2 :: rem2) v_st)), <- (proj1 (key_owner_B_qs_step j s_st idx qa q1 q2 (done ++ op :: nil) (op2 :: rem2) v_st)); reflexivity | exact Hw]] | inversion Heq as [Hbx]; subst bx; simpl in Hq_eq; right; left; exists ba'; rewrite Hq_eq, Ho_eq, Hw_eq; repeat split; reflexivity | right; right; auto]
          | exact Hlen_s].
    - (* B_qs_meas *)
      destruct Hb_qs as [Hidx [-> [Hin_a [Hin_1 [Hin_2 [H12 Hidx_k]]]]]].
      apply In_nth_error in Hin_a as [ia Hia].
      pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) ia qa K.Buyer _ Hia)) as Hqa_lk.
      simpl in HB.
      destruct (step_meas_amp qs s K.Buyer qa _ qs' s' r1 K.Buyer (qstate_dim qs0 + ia) HB Hqa_lk Hstep)
        as [z [rem_d [Hdim_r [Hdim_r' [cm [_ [Hcm [_ [Hwit [Hmap' [Hamp' Hunf]]]]]]]]]]].
      assert (Hv1 : slot_is_in_qs vqs q1 = false) by (apply slot_in_qs_false_of_disj; destruct vqs; [destruct Hdisj_bv as [_ [_ [_ [d4 [d5 [d6 _]]]]]]; auto | exact Logic.I]).
      assert (Hv2 : slot_is_in_qs vqs q2 = false) by (apply slot_in_qs_false_of_disj; destruct vqs; [destruct Hdisj_bv as [_ [_ [_ [_ [_ [_ [d7 [d8 d9]]]]]]]]; auto | exact Logic.I]).
      destruct (kd_qamp_meas_any qs0 k0 k1 qs qs' slots qa K.Buyer q1 q2 K.Buyer K.Buyer (B_qs_idx_kb idx) vqs z rem_d cm Hdim_r Hdim_r' ia Hok Hqamp Hia Hin_1 Hin_2 H12 Hv1 Hv2 Hdisj_bv Hcm Hwit Hamp')
        as [Hz Hqamp'].
      subst z; rewrite subst_proc_val_comm in Hunf.
      set (slots' := firstn ia slots ++ skipn (S ia) slots).
      assert (Hok' : kd_slots_ok qs0 qs' slots') by exact (slots_remove_ok qs0 qs qs' slots ia qa K.Buyer _ Hok Hia ltac:(lia) Hmap').
      assert (Hkeep_in : forall q o wk, In (q, o, wk) slots -> q <> qa -> In (q, o, wk) slots').
      { intros q o wk Hq Hne; rewrite (slots_split_at slots ia _ Hia) in Hq; apply in_app_or in Hq as [Ha|[Heq|Hb]];
          [unfold slots'; apply in_or_app; left; exact Ha | inversion Heq; congruence | unfold slots'; apply in_or_app; right; exact Hb]. }
      assert (Hnd_s : NoDup (map (fun '(q, _, _) => q) slots)) by exact (proj1 (proj2 Hok)).
      assert (Hqa_not_in' : ~ In qa (map (fun '(q, _, _) => q) slots')).
      { pose proof Hnd_s as Hnd2; rewrite (slots_split_at slots ia _ Hia), map_app in Hnd2; simpl in Hnd2.
        unfold slots'; rewrite map_app; exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd2)). }
      exists s_st, (B_after_meas idx), v_st, e_st, (Primitives.Bool false :: QVal qa :: b_env), v_env, slots', keys, None, vqs.
      apply kd_split_inv;
        [destruct idx as [|[|[|[|?]]]]; try lia; kd_unf_one Hunf Hnr | destruct idx as [|[|[|[|?]]]]; try lia; kd_unf_one Hunf Hnr | destruct idx as [|[|[|[|?]]]]; try lia; kd_unf_one Hunf Hnr | destruct idx as [|[|[|[|?]]]]; try lia; kd_unf_one Hunf Hnr
        | kd_none Hstep Hnone | exact Hrq | exact Hok' | exact Hqamp' | exact Hnd_k | exact Hs_c
        | do 4 (destruct idx as [|idx]; [simpl in *; repeat match type of Hb_e with ex _ => destruct Hb_e as [? Hb_e] end; subst b_env; repeat eexists; reflexivity | ]); lia
        | exact Hv_e
        | destruct idx as [|[|[|[|?]]]]; try lia; exact Hb_sync
        | exact Hv_sync
        | destruct idx as [|[|[|[|?]]]]; try lia; simpl in Hbv_sync |- *; exact Hbv_sync
        | destruct v_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | | ]; simpl in Hvb_sync |- *; try exact Hvb_sync; destruct idx as [|[|[|[|?]]]]; try lia; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hvb_sync |- *; try lia; try discriminate; try exact Logic.I
        | exact Hsent
        | destruct idx as [|[|[|[|?]]]]; simpl; try lia; try reflexivity; (split; [lia | reflexivity])
        | destruct v_st; try exact Hv_qs;
            [ destruct Hv_qs as [? [? [? [Hvq [Hi0 [Hi1 [Hi2 [? ?]]]]]]]];
              subst vqs; simpl in Hdisj_bv; destruct Hdisj_bv as [d1 [d2 [d3 _]]];
              repeat split; try assumption; (apply Hkeep_in; [assumption | congruence])
            | destruct Hv_qs as [? [Hvq [Hi0 [Hi1 [Hi2 [? ?]]]]]];
              subst vqs; simpl in Hdisj_bv; destruct Hdisj_bv as [d1 [d2 [d3 _]]];
              repeat split; try assumption; (apply Hkeep_in; [assumption | congruence]) ]
        | exact Logic.I
        | intros k q Hk;
            rewrite (key_owner_B_after_meas k s_st idx qa q1 q2 v_st Hidx);
            apply Hkeep_in; [exact (Hslot_k k q Hk)|];
            intro Heq; subst q;
            destruct (slots_nodup_wk_eq slots qa _ _ _ _ Hnd_s (nth_error_In _ _ Hia) (Hslot_k k qa Hk)) as [_ Hbad]; discriminate
        | intros q o wk Hq;
            assert (Hin_old : In (q, o, wk) slots)
              by (rewrite (slots_split_at slots ia _ Hia); unfold slots' in Hq; apply in_app_or in Hq as [Ha|Hb]; apply in_or_app; [left; exact Ha | right; right; exact Hb]);
            destruct (Hslot_inv q o wk Hin_old) as [|[ [bx [Heq [Hq_eq [Ho_eq Hw_eq]]]] |]];
              [left; destruct H as [j [Hj [Ho Hw]]]; exists j; repeat split; try assumption;
                 rewrite Ho; symmetry; exact (key_owner_B_after_meas j s_st idx qa q1 q2 v_st Hidx)
              |inversion Heq as [Hbx]; subst bx; simpl in Hq_eq; exfalso; apply Hqa_not_in'; apply in_map_iff; exists (q, o, wk); split; [exact Hq_eq | exact Hq]
              |right; right; exact H]
        | unfold slot_entry in *; unfold slots'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; assert (ia < length slots) by (apply nth_error_Some; congruence); lia].
    - (* B_if0 *)
      subst bqs; unfold b_env_keys_ok in Hb_e; cbv beta iota zeta in Hb_e; destruct Hb_e as [qa1 [qa0 Hb_eq]].
      cbn [proc_B B_tail_after_qs] in HB; rewrite subst_env_proc_ite in HB.
      assert (Hev_e : subst_env b_env 0 (Op Or (Var 2 :: Var 0 :: nil)) = Op Or (Val (Primitives.Bool false) :: Val (Primitives.Bool false) :: nil)) by (rewrite Hb_eq; reflexivity).
      rewrite Hev_e in HB.
      destruct (step_inv_If qs s K.Buyer _ _ _ qs' s' r1 HB Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
        simpl in Hev; inversion Hev; subst qs'.
      exists s_st, B_send_k0, v_st, e_st, b_env, v_env, slots, keys, None, vqs.
      apply kd_split_inv; [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_none Hstep Hnone | exact Hrq | exact Hok | exact Hqamp | exact Hnd_k | exact Hs_c | exists qa1, qa0; exact Hb_eq | exact Hv_e | exact Hb_sync | exact Hv_sync | exact Hbv_sync | destruct v_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | | ]; simpl in Hvb_sync |- *; try exact Hvb_sync; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hvb_sync |- *; try lia; try discriminate; try exact Logic.I | exact Hsent | reflexivity | exact Hv_qs | exact Logic.I | exact Hslot_k | exact Hslot_inv | exact Hlen_s].
    - (* B_if1 *)
      subst bqs; unfold b_env_keys_ok in Hb_e; cbv beta iota zeta in Hb_e; destruct Hb_e as [qa3 [qa2 [qa1 [qa0 Hb_eq]]]].
      cbn [proc_B B_tail_after_qs] in HB; rewrite subst_env_proc_ite in HB.
      assert (Hev_e : subst_env b_env 0 (Op Or (Var 2 :: Var 0 :: nil)) = Op Or (Val (Primitives.Bool false) :: Val (Primitives.Bool false) :: nil)) by (rewrite Hb_eq; reflexivity).
      rewrite Hev_e in HB.
      destruct (step_inv_If qs s K.Buyer _ _ _ qs' s' r1 HB Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
        simpl in Hev; inversion Hev; subst qs'.
      exists s_st, B_send_ok, v_st, e_st, b_env, v_env, slots, keys, None, vqs.
      apply kd_split_inv; [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_none Hstep Hnone | exact Hrq | exact Hok | exact Hqamp | exact Hnd_k | exact Hs_c | exists qa3, qa2, qa1, qa0; exact Hb_eq | exact Hv_e | exact Hb_sync | exact Hv_sync | exact Hbv_sync | destruct v_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | | ]; simpl in Hvb_sync |- *; try exact Hvb_sync; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hvb_sync |- *; try lia; try discriminate; try exact Logic.I | exact Hsent | reflexivity | exact Hv_qs | exact Logic.I | exact Hslot_k | exact Hslot_inv | exact Hlen_s].
  Qed.

  Lemma kd_step_tau_verif : forall qs0 k0 k1 sent_ok rq qs (s : session) (qs' : quantum_state) (s' : session) r1,
    (forall pt P, s pt = Some P -> forall R, P <> p_rec R) ->
    kd_inv qs0 k0 k1 sent_ok rq qs s ->
    step (qs, s) (Tau K.Verif) (qs', s') r1 ->
    kd_inv qs0 k0 k1 sent_ok rq qs' s'.
  Proof.
    intros qs0 k0 k1 sent_ok rq qs s qs' s' r1 Hnr Hinv Hstep.
    destruct Hinv as [s_st [b_st [v_st [e_st [b_env [v_env [slots [keys [bqs [vqs
      [HS [HB [HV [HE [Hnone [Hrq [Hok [Hqamp [Hnd_k [Hs_c [Hb_e [Hv_e [Hb_sync [Hv_sync
      [Hbv_sync [Hvb_sync [Hsent [Hb_qs [Hv_qs [Hdisj_bv [Hslot_k [Hslot_inv Hlen_s]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct v_st;
      try (destruct Hv_sync as [Hj_lt _]; do 4 (destruct j as [|j]; [simpl in HV; kd_bad_tau | ]); lia);
      try (simpl in HV; kd_bad_tau).
    - (* V_qs_newq idx *)
      destruct Hv_qs as [Hidx ->].
      assert (Hlen8 : length keys = 8) by (destruct s_st; simpl in Hv_sync, Hs_c; try (destruct Hs_c; lia); exact Hs_c).
      assert (Hget : forall k, k < 8 -> exists qk, nth_error keys k = Some qk /\ nth k keys qk = qk).
      { intros k Hk; destruct (nth_error keys k) as [qk|] eqn:E; [exists qk; split; [reflexivity | exact (nth_of_nth_error _ keys k qk qk E)] | apply nth_error_None in E; lia]. }
      assert (Hqpair : exists q1 q2,
        let '(i1, i2) := V_qs_vars idx in
        nth_error v_env i1 = Some (QVal q1) /\ nth_error v_env i2 = Some (QVal q2) /\
        q1 <> q2 /\
        In (q1, K.Verif, KW_Key (V_qs_idx_kb idx)) slots /\
        In (q2, K.Verif, KW_Key (V_qs_idx_kb idx)) slots /\
        (if idx =? 0 then q1 = nth 4 keys q1 /\ q2 = nth 5 keys q2
         else if idx =? 1 then q1 = nth 6 keys q1 /\ q2 = nth 7 keys q2
         else if idx =? 2 then q1 = nth 0 keys q1 /\ q2 = nth 5 keys q2
         else q1 = nth 2 keys q1 /\ q2 = nth 7 keys q2) /\
        slot_is_in_qs bqs q1 = false /\ slot_is_in_qs bqs q2 = false).
      { assert (Hown_v : forall k qk, nth_error keys k = Some qk ->
          ((idx = 0 /\ (k = 4 \/ k = 5)) \/ (idx = 1 /\ (k = 6 \/ k = 7)) \/
           (idx = 2 /\ (k = 0 \/ k = 5)) \/ (idx = 3 /\ (k = 2 \/ k = 7))) ->
          In (qk, K.Verif, KW_Key (V_qs_idx_kb idx)) slots).
        { intros k qk Hk Hc; pose proof (Hslot_k k qk Hk) as Hs.
          assert (Hs_done : s_st = S_done) by (destruct s_st; simpl in Hv_sync, Hs_c; try (destruct Hs_c; lia); reflexivity).
          subst s_st.
          destruct Hc as [[-> [->| ->]]|[[-> [->| ->]]|[[-> [->| ->]]|[-> [->| ->]]]]];
            unfold key_owner, V_qs_idx_kb, S_key in *; simpl in *;
            try (rewrite Hvb_sync in Hs; simpl in Hs); exact Hs. }
        assert (Hbn : forall k qk, nth_error keys k = Some qk ->
          ((idx = 0 /\ (k = 4 \/ k = 5)) \/ (idx = 1 /\ (k = 6 \/ k = 7)) \/
           (idx = 2 /\ (k = 0 \/ k = 5)) \/ (idx = 3 /\ (k = 2 \/ k = 7))) ->
          slot_is_in_qs bqs qk = false).
        { intros k qk Hk Hc.
          assert (Hk_bound : idx < 2 -> 4 <= k)
            by (destruct Hc as [[-> [->| ->]]|[[-> [->| ->]]|[[-> [->| ->]]|[-> [->| ->]]]]]; lia).
          apply slot_in_qs_false_of_disj.
          destruct b_st as [| | idx0 qa0 qb1 qb2 done0 rem0 | idx0 qa0 qb1 qb2 | | | | | | | | ];
            try (simpl in Hb_qs; first [rewrite Hb_qs | rewrite (proj2 Hb_qs)]; exact Logic.I).
          - destruct Hb_qs as [Hidx0 [_ [_ [-> [Hin_a [_ [_ [_ Hbp]]]]]]]]; simpl.
            assert (Hidx_lt2 : idx < 2) by (destruct idx as [|[|[|[|?]]]]; simpl in Hvb_sync; try lia; discriminate).
            pose proof (Hk_bound Hidx_lt2) as Hk_ge4.
            assert (Hidx0_lt2 : idx0 < 2) by (destruct idx as [|[|[|[|?]]]]; destruct idx0 as [|[|[|[|?]]]]; simpl in Hvb_sync; try discriminate; lia).
            split; [intro Heq; rewrite Heq in Hk; destruct (slots_nodup_wk_eq slots qa0 _ _ _ _ (proj1 (proj2 Hok)) Hin_a (Hslot_k k qa0 Hk)) as [_ Hbad]; discriminate |].
            destruct idx0 as [|[|?]];
              [ cbv beta iota delta [Nat.eqb] in Hbp; destruct Hbp as [Eq1 Eq2]; split;
                [ exact (nth_error_keys_ne keys k 0 qk qb1 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 0 qb1 ltac:(lia) Eq1))
                | exact (nth_error_keys_ne keys k 1 qk qb2 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 1 qb2 ltac:(lia) Eq2)) ]
              | cbv beta iota delta [Nat.eqb] in Hbp; destruct Hbp as [Eq1 Eq2]; split;
                [ exact (nth_error_keys_ne keys k 2 qk qb1 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 2 qb1 ltac:(lia) Eq1))
                | exact (nth_error_keys_ne keys k 3 qk qb2 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 3 qb2 ltac:(lia) Eq2)) ]
              | lia ].
          - destruct Hb_qs as [Hidx0 [-> [Hin_a [_ [_ [_ Hbp]]]]]]; simpl.
            assert (Hidx_lt2 : idx < 2) by (destruct idx as [|[|[|[|?]]]]; simpl in Hvb_sync; try lia; discriminate).
            pose proof (Hk_bound Hidx_lt2) as Hk_ge4.
            assert (Hidx0_lt2 : idx0 < 2) by (destruct idx as [|[|[|[|?]]]]; destruct idx0 as [|[|[|[|?]]]]; simpl in Hvb_sync; try discriminate; lia).
            split; [intro Heq; rewrite Heq in Hk; destruct (slots_nodup_wk_eq slots qa0 _ _ _ _ (proj1 (proj2 Hok)) Hin_a (Hslot_k k qa0 Hk)) as [_ Hbad]; discriminate |].
            destruct idx0 as [|[|?]];
              [ cbv beta iota delta [Nat.eqb] in Hbp; destruct Hbp as [Eq1 Eq2]; split;
                [ exact (nth_error_keys_ne keys k 0 qk qb1 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 0 qb1 ltac:(lia) Eq1))
                | exact (nth_error_keys_ne keys k 1 qk qb2 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 1 qb2 ltac:(lia) Eq2)) ]
              | cbv beta iota delta [Nat.eqb] in Hbp; destruct Hbp as [Eq1 Eq2]; split;
                [ exact (nth_error_keys_ne keys k 2 qk qb1 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 2 qb1 ltac:(lia) Eq1))
                | exact (nth_error_keys_ne keys k 3 qk qb2 Hnd_k ltac:(lia) Hk (nth_error_of_nth _ keys 3 qb2 ltac:(lia) Eq2)) ]
              | lia ]. }
        destruct idx as [|[|[|[|?]]]]; try lia;
          unfold v_env_keys_ok, V_qs_vars in Hv_e |- *.
        - subst v_env; destruct (Hget 4 ltac:(lia)) as [qa' [Hka Hna]]; destruct (Hget 5 ltac:(lia)) as [qb' [Hkb Hnb]];
          exists qa', qb'; repeat split;
            [ cbn [nth_error]; rewrite (nth_of_nth_error _ keys 4 _ qa' Hka); reflexivity
            | cbn [nth_error]; rewrite (nth_of_nth_error _ keys 5 _ qb' Hkb); reflexivity
            | eapply nth_error_keys_ne; [exact Hnd_k | | exact Hka | exact Hkb]; lia
            | eapply Hown_v; [exact Hka | auto 10]
            | eapply Hown_v; [exact Hkb | auto 10]
            | symmetry; exact Hna
            | symmetry; exact Hnb
            | eapply Hbn; [exact Hka | auto 10]
            | eapply Hbn; [exact Hkb | auto 10] ].
        - destruct Hv_e as [qa0 Hv_e]; subst v_env;
          destruct (Hget 6 ltac:(lia)) as [qa' [Hka Hna]]; destruct (Hget 7 ltac:(lia)) as [qb' [Hkb Hnb]];
          exists qa', qb'; repeat split;
            [ cbn [nth_error]; rewrite (nth_of_nth_error _ keys 6 _ qa' Hka); reflexivity
            | cbn [nth_error]; rewrite (nth_of_nth_error _ keys 7 _ qb' Hkb); reflexivity
            | eapply nth_error_keys_ne; [exact Hnd_k | | exact Hka | exact Hkb]; lia
            | eapply Hown_v; [exact Hka | auto 10]
            | eapply Hown_v; [exact Hkb | auto 10]
            | symmetry; exact Hna
            | symmetry; exact Hnb
            | eapply Hbn; [exact Hka | auto 10]
            | eapply Hbn; [exact Hkb | auto 10] ].
        - destruct Hv_e as [qa1 [qa0 Hv_e]]; subst v_env;
          destruct (Hget 0 ltac:(lia)) as [qa' [Hka Hna]]; destruct (Hget 5 ltac:(lia)) as [qb' [Hkb Hnb]];
          exists qa', qb'; repeat split;
            [ cbn [nth_error]; rewrite (nth_of_nth_error _ keys 0 _ qa' Hka); reflexivity
            | cbn [nth_error]; rewrite (nth_of_nth_error _ keys 5 _ qb' Hkb); reflexivity
            | eapply nth_error_keys_ne; [exact Hnd_k | | exact Hka | exact Hkb]; lia
            | eapply Hown_v; [exact Hka | auto 10]
            | eapply Hown_v; [exact Hkb | auto 10]
            | symmetry; exact Hna
            | symmetry; exact Hnb
            | eapply Hbn; [exact Hka | auto 10]
            | eapply Hbn; [exact Hkb | auto 10] ].
        - destruct Hv_e as [qa2 [qa1 [qa0 Hv_e]]]; subst v_env;
          destruct (Hget 2 ltac:(lia)) as [qa' [Hka Hna]]; destruct (Hget 7 ltac:(lia)) as [qb' [Hkb Hnb]];
          exists qa', qb'; repeat split;
            [ cbn [nth_error]; rewrite (nth_of_nth_error _ keys 2 _ qa' Hka); reflexivity
            | cbn [nth_error]; rewrite (nth_of_nth_error _ keys 7 _ qb' Hkb); reflexivity
            | eapply nth_error_keys_ne; [exact Hnd_k | | exact Hka | exact Hkb]; lia
            | eapply Hown_v; [exact Hka | auto 10]
            | eapply Hown_v; [exact Hkb | auto 10]
            | symmetry; exact Hna
            | symmetry; exact Hnb
            | eapply Hbn; [exact Hka | auto 10]
            | eapply Hbn; [exact Hkb | auto 10] ]. }
      destruct (V_qs_vars idx) as [i1 i2] eqn:Evv.
      destruct Hqpair as [q1 [q2 [Hnb1 [Hnb2 [H12 [Hin1 [Hin2 [Hidx_k [Hb1 Hb2]]]]]]]]].
      replace (proc_V v_env (V_qs_newq idx))
        with (p_newq (subst_env_proc v_env 1 (H (Var 0) (CSWAP (Var 0) (Var (S i1)) (Var (S i2)) (H (Var 0) (p_measure (Var 0) (V_tail_after_qs idx))))))) in HV
        by (cbn [proc_V]; rewrite Evv; unfold K.QS; cbn [incr_free_expression Nat.leb]; rewrite !Nat.add_1_r; reflexivity).
      destruct (step_newq_amp qs s K.Verif _ qs' s' r1 HV Hstep)
        as [qa [Hfresh [Hdim1 [Hqa_lk [Hneq1 [Hamp1 [Hunf _]]]]]]].
      rewrite subst_proc_val_comm in Hunf.
      rewrite (subst_env_proc_qs_body qa v_env i1 i2 q1 q2 (V_tail_after_qs idx) Hnb1 Hnb2) in Hunf.
      set (slots' := slots ++ (qa, K.Verif, KW_Anc K.Verif) :: nil).
      set (va' := (mk_active_qs (qa) (q1) (q2) (V_qs_idx_kb idx) (nil))).
      destruct (slots_newq_ok qs0 qs qs' slots K.Verif qa (KW_Anc K.Verif) Hok Hfresh Hdim1 Hqa_lk Hneq1)
        as [Hok' [_ Hni_qa]].
      assert (Hqamp' : kd_qamp qs0 k0 k1 qs' slots' bqs (Some va')).
      { assert (Hba_qa : slot_is_in_qs bqs qa = false).
        { destruct b_st; simpl in Hb_qs; try (destruct Hb_qs as [_ ->]; reflexivity); try (subst bqs; reflexivity);
            repeat match goal with H : _ /\ _ |- _ => destruct H end; subst bqs; unfold slot_is_in_qs; simpl;
            repeat match goal with H : In (?x, ?o, ?wk) slots |- context[qr_dec qa ?x] => destruct (qr_dec qa x) as [Heq|]; [exfalso; apply Hni_qa; subst qa; apply in_map_iff; exists (x, o, wk); split; [reflexivity | exact H] |] end; reflexivity. }
        apply kd_qamp_newq_swap; apply kd_qamp_newq_any with (qs := qs) (o1 := K.Verif) (o2 := K.Verif) (Hdim1 := Hdim1);
          try assumption; try (apply kd_qamp_newq_swap; exact Hqamp). }
      exists s_st, b_st, (V_qs_run idx qa q1 q2 nil qs_all_ops), e_st, b_env, v_env, slots', keys, bqs, (Some va').
      apply kd_split_inv;
        [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr
        | kd_none Hstep Hnone | exact Hrq | exact Hok' | exact Hqamp' | exact Hnd_k | exact Hs_c
        | exact Hb_e
        | destruct idx as [|[|[|?]]]; exact Hv_e
        | exact Hb_sync
        | destruct idx as [|[|[|?]]]; exact Hv_sync
        | destruct b_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | ]; simpl in Hbv_sync |- *; try exact Hbv_sync; destruct idx as [|[|[|[|?]]]]; try lia; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hbv_sync |- *; try lia; try (destruct Hbv_sync; discriminate); try discriminate; try exact Logic.I
        | destruct idx as [|[|[|?]]]; exact Hvb_sync
        | destruct sent_ok; [destruct Hsent as [Hbad _]; discriminate | split; [discriminate | exact (proj2 Hsent)]]
        | destruct b_st; try exact Hb_qs; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; try assumption; try (unfold slots'; apply in_or_app; left; assumption)
        | repeat split; try assumption; try reflexivity; try (unfold qs_all_ops; discriminate); try (unfold slots'; apply in_or_app; first [left; assumption | right; left; reflexivity])
        | destruct bqs as [ba|]; [|exact Logic.I];
          assert (Hba_ne : forall r ow wk, In (r, ow, wk) slots -> r <> qa)
            by (intros r ow wk Hr ->; apply Hni_qa; apply in_map_iff; exists (qa, ow, wk); auto);
          destruct b_st as [| | idx0 qa0 qb1 qb2 done0 rem0 | idx0 qa0 qb1 qb2 | | | | | | | | ];
            simpl in Hb_qs; try (destruct Hb_qs as [_ Hbad]; discriminate); try discriminate;
            [ destruct Hb_qs as [Hidx0 [_ [_ [Hba [Hin_ba [Hin_b1 [Hin_b2 [_ Hbp]]]]]]]]
            | destruct Hb_qs as [Hidx0 [Hba [Hin_ba [Hin_b1 [Hin_b2 [_ Hbp]]]]]] ];
            (injection Hba as ->; simpl;
             assert (Hdj : qb1 <> q1 /\ qb1 <> q2 /\ qb2 <> q1 /\ qb2 <> q2)
               by (eapply (b_qs_keys_disjoint keys Hnd_k idx0 qb1 qb2 (mk_active_qs qa q1 q2 false nil));
                   try eassumption;
                   destruct idx as [|[|[|[|?]]]]; destruct idx0 as [|[|[|[|?]]]]; simpl in Hbv_sync, Hvb_sync; try discriminate; lia);
             repeat split;
               [ exact (Hba_ne _ _ _ Hin_ba)
               | intro Heq; subst q1; destruct (slots_nodup_wk_eq slots qa0 _ _ _ _ (proj1 (proj2 Hok)) Hin_ba Hin1) as [_ Hbad]; discriminate
               | intro Heq; subst q2; destruct (slots_nodup_wk_eq slots qa0 _ _ _ _ (proj1 (proj2 Hok)) Hin_ba Hin2) as [_ Hbad]; discriminate
               | exact (Hba_ne _ _ _ Hin_b1)
               | exact (proj1 Hdj)
               | exact (proj1 (proj2 Hdj))
               | exact (Hba_ne _ _ _ Hin_b2)
               | exact (proj1 (proj2 (proj2 Hdj)))
               | exact (proj2 (proj2 (proj2 Hdj))) ])
        | intros k q Hk; rewrite (proj1 (key_owner_V_qs_step k s_st b_st idx qa q1 q2 nil qs_all_ops)); unfold slots'; apply in_or_app; left; exact (Hslot_k k q Hk)
        | intros q o wk Hin; unfold slots' in Hin; apply in_app_or in Hin as [Hold|[Heq|[]]];
            [destruct (Hslot_inv q o wk Hold) as [[j [Hj [Ho Hw]]]|[Hba|[? [Hbad _]]]]; [left; exists j; split; [exact Hj | split; [rewrite Ho; symmetry; exact (proj1 (key_owner_V_qs_step j s_st b_st idx qa q1 q2 nil qs_all_ops)) | exact Hw]] | right; left; exact Hba | discriminate]
            |inversion Heq; right; right; exists va'; auto]
        | unfold slots'; rewrite length_app; simpl; lia].
    - (* V_qs_run *)
      destruct Hv_qs as [Hidx [Hrem_ne [Hops [-> [Hin_a [Hin_1 [Hin_2 [H12 Hidx_k]]]]]]]].
      destruct rem as [|op rem']; [exfalso; exact (Hrem_ne eq_refl)|].
      apply In_nth_error in Hin_a as [ia Hia].
      apply In_nth_error in Hin_1 as [i1 Hi1].
      apply In_nth_error in Hin_2 as [i2 Hi2].
      pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) ia qa K.Verif _ Hia)) as Hqa_lk.
      pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) i1 q1 K.Verif _ Hi1)) as Hq1_lk.
      pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) i2 q2 K.Verif _ Hi2)) as Hq2_lk.
      assert (Hstep_g : exists (Hdim1 : qstate_dim qs' = qstate_dim qs),
        qstate_map qs' = qstate_map qs /\
        (forall g, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g =
           amp (qstate_dim qs)
             (uc_eval (match op with
                       | QG_Ha => @SQIR.H (qstate_dim qs) (qstate_dim qs0 + ia)
                       | QG_Hc => @SQIR.H (qstate_dim qs) (qstate_dim qs0 + i2)
                       | QG_Ta => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + ia)
                       | QG_Tb => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + i1)
                       | QG_Tc => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + i2)
                       | QG_Sb => @SQIR.P (qstate_dim qs) (qstate_dim qs0 + i1)
                       | QG_Sc => @SQIR.P (qstate_dim qs) (qstate_dim qs0 + i2)
                       | QG_CNOT_ab => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + ia) (qstate_dim qs0 + i1)
                       | QG_CNOT_ac => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + ia) (qstate_dim qs0 + i2)
                       | QG_CNOT_bc => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + i1) (qstate_dim qs0 + i2)
                       | QG_CNOT_cb => @SQIR.CNOT (qstate_dim qs) (qstate_dim qs0 + i2) (qstate_dim qs0 + i1)
                       end) × qstate_vec qs) g) /\
        unfoldM (insert s K.Verif (run_qs_ops rem' qa q1 q2 (p_measure (Val (QVal qa)) (subst_env_proc (QVal qa :: v_env) 1 (V_tail_after_qs idx))))) s').
      { destruct op; simpl in HV;
          first [destruct (step_unitary_1_amp qs s K.Verif _ _ _ qs' s' r1 K.Verif _ HV ltac:(eassumption) Hstep) as [Hd [_ [Hm [Ha [Hu _]]]]]; exists Hd; repeat split; assumption
                |destruct (step_unitary_2_amp qs s K.Verif _ _ _ _ qs' s' r1 K.Verif _ K.Verif _ HV ltac:(eassumption) ltac:(eassumption) Hstep) as [Hd [_ [_ [_ [_ [Hm [Ha [Hu _]]]]]]]]; exists Hd; repeat split; assumption]. }
      destruct Hstep_g as [Hdim1 [Hmap1 [Hamp1 Hunf]]].
      assert (Hqamp' : kd_qamp qs0 k0 k1 qs' slots bqs (Some (mk_active_qs (qa) (q1) (q2) (V_qs_idx_kb idx) (done ++ op :: nil)))).
      { apply kd_qamp_newq_swap.
        exact (kd_qamp_gate_any qs0 k0 k1 qs qs' slots qa K.Verif q1 q2 K.Verif K.Verif (V_qs_idx_kb idx) done op rem' bqs Hdim1 ia i1 i2 Hok (proj1 (kd_qamp_newq_swap _ _ _ _ _ _ _) Hqamp) Hia Hi1 Hi2 H12 (kd_disj_sym bqs (Some (mk_active_qs qa q1 q2 (V_qs_idx_kb idx) done)) Hdisj_bv) Hamp1). }
      assert (Hok' : kd_slots_ok qs0 qs' slots) by (destruct Hok as [a1 [a2 [a3 [a4 a5]]]]; unfold kd_slots_ok; rewrite Hdim1, Hmap1; exact (conj a1 (conj a2 (conj a3 (conj a4 a5))))).
      set (va' := (mk_active_qs (qa) (q1) (q2) (V_qs_idx_kb idx) (done ++ op :: nil))).
      destruct rem' as [|op2 rem2].
      + exists s_st, b_st, (V_qs_meas idx qa q1 q2), e_st, b_env, v_env, slots, keys, bqs, (Some va').
        apply kd_split_inv;
          [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr
          | kd_none Hstep Hnone | exact Hrq | exact Hok' | exact Hqamp' | exact Hnd_k | exact Hs_c
          | exact Hb_e | destruct idx as [|[|[|?]]]; exact Hv_e | exact Hb_sync | destruct idx as [|[|[|?]]]; exact Hv_sync
          | destruct b_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | ]; simpl in Hbv_sync |- *; try exact Hbv_sync; destruct idx as [|[|[|[|?]]]]; try lia; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hbv_sync |- *; try lia; try (destruct Hbv_sync; discriminate); try discriminate; try exact Logic.I
          | destruct idx as [|[|[|?]]]; exact Hvb_sync
          | destruct sent_ok; [destruct Hsent as [Hbad _]; discriminate | split; [discriminate | exact (proj2 Hsent)]]
          | exact Hb_qs | repeat split; try assumption; try (unfold va'; rewrite Hops; reflexivity); try (exact (nth_error_In _ _ Hia)); try (exact (nth_error_In _ _ Hi1)); try (exact (nth_error_In _ _ Hi2)); exact Hidx_k | exact Hdisj_bv
          | intros k q Hk; rewrite (proj2 (key_owner_V_qs_step k s_st b_st idx qa q1 q2 nil nil)), <- (proj1 (key_owner_V_qs_step k s_st b_st idx qa q1 q2 done (op :: nil))); exact (Hslot_k k q Hk)
          | intros q o wk Hq; destruct (Hslot_inv q o wk Hq) as [[j [Hj [Ho Hw]]]|[| [vx [Heq [Hq_eq [Ho_eq Hw_eq]]]]]]; [left; exists j; split; [exact Hj | split; [rewrite Ho, (proj1 (key_owner_V_qs_step j s_st b_st idx qa q1 q2 done (op :: nil))), <- (proj2 (key_owner_V_qs_step j s_st b_st idx qa q1 q2 nil nil)); reflexivity | exact Hw]] | right; left; exact H | inversion Heq as [Hvx]; subst vx; simpl in Hq_eq; right; right; exists va'; rewrite Hq_eq, Ho_eq, Hw_eq; repeat split; reflexivity]
          | exact Hlen_s].
      + exists s_st, b_st, (V_qs_run idx qa q1 q2 (done ++ op :: nil) (op2 :: rem2)), e_st, b_env, v_env, slots, keys, bqs, (Some va').
        apply kd_split_inv;
          [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr
          | kd_none Hstep Hnone | exact Hrq | exact Hok' | exact Hqamp' | exact Hnd_k | exact Hs_c
          | exact Hb_e | destruct idx as [|[|[|?]]]; exact Hv_e | exact Hb_sync | destruct idx as [|[|[|?]]]; exact Hv_sync
          | destruct b_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | ]; simpl in Hbv_sync |- *; try exact Hbv_sync; destruct idx as [|[|[|[|?]]]]; try lia; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hbv_sync |- *; try lia; try (destruct Hbv_sync; discriminate); try discriminate; try exact Logic.I
          | destruct idx as [|[|[|?]]]; exact Hvb_sync
          | destruct sent_ok; [destruct Hsent as [Hbad _]; discriminate | split; [discriminate | exact (proj2 Hsent)]]
          | exact Hb_qs | repeat split; try assumption; try reflexivity; try discriminate; try (rewrite <- app_assoc; exact Hops); try (exact (nth_error_In _ _ Hia)); try (exact (nth_error_In _ _ Hi1)); try (exact (nth_error_In _ _ Hi2)); exact Hidx_k | exact Hdisj_bv
          | intros k q Hk; rewrite (proj1 (key_owner_V_qs_step k s_st b_st idx qa q1 q2 (done ++ op :: nil) (op2 :: rem2))), <- (proj1 (key_owner_V_qs_step k s_st b_st idx qa q1 q2 done (op :: op2 :: rem2))); exact (Hslot_k k q Hk)
          | intros q o wk Hq; destruct (Hslot_inv q o wk Hq) as [[j [Hj [Ho Hw]]]|[| [vx [Heq [Hq_eq [Ho_eq Hw_eq]]]]]]; [left; exists j; split; [exact Hj | split; [rewrite Ho, (proj1 (key_owner_V_qs_step j s_st b_st idx qa q1 q2 done (op :: op2 :: rem2))), <- (proj1 (key_owner_V_qs_step j s_st b_st idx qa q1 q2 (done ++ op :: nil) (op2 :: rem2))); reflexivity | exact Hw]] | right; left; exact H | inversion Heq as [Hvx]; subst vx; simpl in Hq_eq; right; right; exists va'; rewrite Hq_eq, Ho_eq, Hw_eq; repeat split; reflexivity]
          | exact Hlen_s].
    - (* V_qs_meas *)
      destruct Hv_qs as [Hidx [-> [Hin_a [Hin_1 [Hin_2 [H12 Hidx_k]]]]]].
      apply In_nth_error in Hin_a as [ia Hia].
      pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) ia qa K.Verif _ Hia)) as Hqa_lk.
      simpl in HV.
      destruct (step_meas_amp qs s K.Verif qa _ qs' s' r1 K.Verif (qstate_dim qs0 + ia) HV Hqa_lk Hstep)
        as [z [rem_d [Hdim_r [Hdim_r' [cm [_ [Hcm [_ [Hwit [Hmap' [Hamp' Hunf]]]]]]]]]]].
      pose proof (kd_disj_sym bqs (Some (mk_active_qs qa q1 q2 (V_qs_idx_kb idx) qs_all_ops)) Hdisj_bv) as Hdisj_vb.
      assert (Hb1 : slot_is_in_qs bqs q1 = false) by (apply slot_in_qs_false_of_disj; destruct bqs; [destruct Hdisj_vb as [_ [_ [_ [d4 [d5 [d6 _]]]]]]; auto | exact Logic.I]).
      assert (Hb2 : slot_is_in_qs bqs q2 = false) by (apply slot_in_qs_false_of_disj; destruct bqs; [destruct Hdisj_vb as [_ [_ [_ [_ [_ [_ [d7 [d8 d9]]]]]]]]; auto | exact Logic.I]).
      destruct (kd_qamp_meas_any qs0 k0 k1 qs qs' slots qa K.Verif q1 q2 K.Verif K.Verif (V_qs_idx_kb idx) bqs z rem_d cm Hdim_r Hdim_r' ia Hok (proj1 (kd_qamp_newq_swap _ _ _ _ _ _ _) Hqamp) Hia Hin_1 Hin_2 H12 Hb1 Hb2 Hdisj_vb Hcm Hwit Hamp')
        as [Hz Hqamp_sw].
      assert (Hqamp' : kd_qamp qs0 k0 k1 qs' (firstn ia slots ++ skipn (S ia) slots) bqs None)
        by exact (proj1 (kd_qamp_newq_swap _ _ _ _ _ _ _) Hqamp_sw).
      subst z; rewrite subst_proc_val_comm in Hunf.
      set (slots' := firstn ia slots ++ skipn (S ia) slots).
      assert (Hok' : kd_slots_ok qs0 qs' slots') by exact (slots_remove_ok qs0 qs qs' slots ia qa K.Verif _ Hok Hia ltac:(lia) Hmap').
      assert (Hkeep_in : forall q o wk, In (q, o, wk) slots -> q <> qa -> In (q, o, wk) slots').
      { intros q o wk Hq Hne; rewrite (slots_split_at slots ia _ Hia) in Hq; apply in_app_or in Hq as [Ha|[Heq|Hb]];
          [unfold slots'; apply in_or_app; left; exact Ha | inversion Heq; congruence | unfold slots'; apply in_or_app; right; exact Hb]. }
      assert (Hnd_s : NoDup (map (fun '(q, _, _) => q) slots)) by exact (proj1 (proj2 Hok)).
      assert (Hqa_not_in' : ~ In qa (map (fun '(q, _, _) => q) slots')).
      { pose proof Hnd_s as Hnd2; rewrite (slots_split_at slots ia _ Hia), map_app in Hnd2; simpl in Hnd2.
        unfold slots'; rewrite map_app; exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd2)). }
      exists s_st, b_st, (V_after_meas idx), e_st, b_env, (Primitives.Bool false :: QVal qa :: v_env), slots', keys, bqs, None.
      apply kd_split_inv;
        [destruct idx as [|[|[|[|?]]]]; try lia; kd_unf_one Hunf Hnr | destruct idx as [|[|[|[|?]]]]; try lia; kd_unf_one Hunf Hnr | destruct idx as [|[|[|[|?]]]]; try lia; kd_unf_one Hunf Hnr | destruct idx as [|[|[|[|?]]]]; try lia; kd_unf_one Hunf Hnr
        | kd_none Hstep Hnone | exact Hrq | exact Hok' | exact Hqamp' | exact Hnd_k | exact Hs_c
        | exact Hb_e
        | do 4 (destruct idx as [|idx]; [simpl in *; repeat match type of Hv_e with ex _ => destruct Hv_e as [? Hv_e] end; subst v_env; repeat eexists; reflexivity | ]); lia
        | exact Hb_sync
        | destruct idx as [|[|[|[|?]]]]; try lia; exact Hv_sync
        | destruct b_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | ]; simpl in Hbv_sync |- *; try exact Hbv_sync; destruct idx as [|[|[|[|?]]]]; try lia; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hbv_sync |- *; try lia; try (destruct Hbv_sync; discriminate); try discriminate; try exact Logic.I
        | destruct idx as [|[|[|[|?]]]]; try lia; simpl in Hvb_sync |- *; exact Hvb_sync
        | destruct sent_ok; [destruct Hsent as [Hbad _]; discriminate | split; [destruct idx as [|[|[|[|?]]]]; try lia; discriminate | exact (proj2 Hsent)]]
        | destruct b_st; try exact Hb_qs;
            [ destruct Hb_qs as [? [? [? [Hbq [Hi0 [Hi1 [Hi2 [? ?]]]]]]]];
              subst bqs; simpl in Hdisj_vb; destruct Hdisj_vb as [d1 [d2 [d3 _]]];
              repeat split; try assumption; (apply Hkeep_in; [assumption | congruence])
            | destruct Hb_qs as [? [Hbq [Hi0 [Hi1 [Hi2 [? ?]]]]]];
              subst bqs; simpl in Hdisj_vb; destruct Hdisj_vb as [d1 [d2 [d3 _]]];
              repeat split; try assumption; (apply Hkeep_in; [assumption | congruence]) ]
        | destruct idx as [|[|[|[|?]]]]; simpl; try lia; try reflexivity; (split; [lia | reflexivity])
        | destruct bqs; exact Logic.I
        | intros k q Hk;
            rewrite (key_owner_V_after_meas k s_st b_st idx qa q1 q2 Hidx);
            apply Hkeep_in; [exact (Hslot_k k q Hk)|];
            intro Heq; subst q;
            destruct (slots_nodup_wk_eq slots qa _ _ _ _ Hnd_s (nth_error_In _ _ Hia) (Hslot_k k qa Hk)) as [_ Hbad]; discriminate
        | intros q o wk Hq;
            assert (Hin_old : In (q, o, wk) slots)
              by (rewrite (slots_split_at slots ia _ Hia); unfold slots' in Hq; apply in_app_or in Hq as [Ha|Hb]; apply in_or_app; [left; exact Ha | right; right; exact Hb]);
            destruct (Hslot_inv q o wk Hin_old) as [|[| [vx [Heq [Hq_eq [Ho_eq Hw_eq]]]]]];
              [left; destruct H as [j [Hj [Ho Hw]]]; exists j; repeat split; try assumption;
                 rewrite Ho; symmetry; exact (key_owner_V_after_meas j s_st b_st idx qa q1 q2 Hidx)
              | right; left; exact H
              |inversion Heq as [Hvx]; subst vx; simpl in Hq_eq; exfalso; apply Hqa_not_in'; apply in_map_iff; exists (q, o, wk); split; [exact Hq_eq | exact Hq]]
        | unfold slot_entry in *; unfold slots'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; assert (ia < length slots) by (apply nth_error_Some; congruence); lia].
    - (* V_if0 *)
      subst vqs; unfold v_env_keys_ok in Hv_e; cbv beta iota zeta in Hv_e; destruct Hv_e as [qa1 [qa0 Hv_eq]].
      cbn [proc_V V_tail_after_qs] in HV; rewrite subst_env_proc_ite in HV.
      assert (Hev_e : subst_env v_env 0 (Op Or (Var 4 :: Var 2 :: nil)) = Op Or (Val (Primitives.Bool false) :: Val (Primitives.Bool false) :: nil)) by (rewrite Hv_eq; reflexivity).
      rewrite Hev_e in HV.
      destruct (step_inv_If qs s K.Verif _ _ _ qs' s' r1 HV Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
        simpl in Hev; inversion Hev; subst qs'.
      exists s_st, b_st, V_send_k0, e_st, b_env, v_env, slots, keys, bqs, None.
      apply kd_split_inv; [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_none Hstep Hnone | exact Hrq | exact Hok | exact Hqamp | exact Hnd_k | exact Hs_c | exact Hb_e | exists qa1, qa0; exact Hv_eq | exact Hb_sync | exact Hv_sync | destruct b_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | ]; simpl in Hbv_sync |- *; try exact Hbv_sync; try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hbv_sync |- *; try lia; try (destruct Hbv_sync; discriminate); try discriminate; try exact Logic.I; auto | exact Hvb_sync | destruct sent_ok; [destruct Hsent as [Hbad _]; discriminate | split; [discriminate | exact (proj2 Hsent)]] | exact Hb_qs | reflexivity | destruct bqs; exact Logic.I | exact Hslot_k | exact Hslot_inv | exact Hlen_s].
    - (* V_if1 *)
      subst vqs; unfold v_env_keys_ok in Hv_e; cbv beta iota zeta in Hv_e; destruct Hv_e as [qa3 [qa2 [qa1 [qa0 Hv_eq]]]].
      cbn [proc_V V_tail_after_qs] in HV; rewrite subst_env_proc_ite in HV.
      assert (Hev_e : subst_env v_env 0 (Op Or (Var 2 :: Var 0 :: nil)) = Op Or (Val (Primitives.Bool false) :: Val (Primitives.Bool false) :: nil)) by (rewrite Hv_eq; reflexivity).
      rewrite Hev_e in HV.
      destruct (step_inv_If qs s K.Verif _ _ _ qs' s' r1 HV Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
        simpl in Hev; inversion Hev; subst qs'.
      exists s_st, b_st, V_send_env, e_st, b_env, v_env, slots, keys, bqs, None.
      apply kd_split_inv; [kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_unf_one Hunf Hnr | kd_none Hstep Hnone | exact Hrq | exact Hok | exact Hqamp | exact Hnd_k | exact Hs_c | exact Hb_e | exists qa3, qa2, qa1, qa0; exact Hv_eq | exact Hb_sync | exact Hv_sync | rewrite Hvb_sync; simpl; lia | exact Hvb_sync | destruct sent_ok; [destruct Hsent as [Hbad _]; discriminate | split; [discriminate | exact (proj2 Hsent)]] | exact Hb_qs | reflexivity | destruct bqs; exact Logic.I | exact Hslot_k | exact Hslot_inv | exact Hlen_s].
  Qed.

  Lemma kd_step_tx_seller : forall s_st qs0 k0 k1 sent_ok rq qs (s : session) (qs' : quantum_state) (s' : session) r1 p2 l v la end_state r2,
    (forall pt P, s pt = Some P -> forall R, P <> p_rec R) ->
    (match s_st with S_qow _ => False | _ => True end) ->
    kd_inv_at s_st qs0 k0 k1 sent_ok rq qs s ->
    step (qs, s) (Transmit K.Seller p2 l v) (qs', s') r1 ->
    multistep (qs', s') la end_state r2 ->
    finished (snd end_state) ->
    (Transmit K.Seller p2 l v <> Transmit K.Verif Env K.l_ok (Primitives.Bool false) /\
     Transmit K.Seller p2 l v <> Transmit K.Verif Env K.l_abort (Primitives.Bool false)) /\
    exists s_post, kd_inv qs0 k0 k1 sent_ok rq qs' s_post /\ multistep (qs', s_post) la end_state r2.
  Proof.
    intros s_st qs0 k0 k1 sent_ok rq qs s qs' s' r1 p2 l v la end_state r2 Hnr Hnot_qow Hinv Hstep Htail Hfin.
    split; [split; discriminate|].
    destruct Hinv as [b_st [v_st [e_st [b_env [v_env [slots [keys [bqs [vqs
      [HS [HB [HV [HE [Hnone [Hrq [Hok [Hqamp [Hnd_k [Hs_c [Hb_e [Hv_e [Hb_sync [Hv_sync
      [Hbv_sync [Hvb_sync [Hsent [Hb_qs [Hv_qs [Hdisj_bv [Hslot_k [Hslot_inv Hlen_s]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct s_st as [j|j q_s|]; [contradiction | | simpl in HS; destruct (s p2) as [P2|] eqn:Hp2; [kd_bad_tx Hnr | exfalso; exact (proj2 (step_participants_present _ _ _ _ _ _ Hstep) Hp2)]].
    cbn [proc_S] in HS.
    destruct Hs_c as [Hj [Hlen_k Hnth_j]].
    assert (He_wait : sent_ok = false /\ e_st = E_wait).
    { destruct v_st; simpl in Hv_sync; try lia; destruct sent_ok; [destruct Hsent as [Hbad _]; discriminate | split; [reflexivity | exact (proj2 Hsent)]]. }
    assert (Hpres := proj2 (step_participants_present qs s _ qs' s' r1 Hstep)).
    assert (Hp2_cases : p2 = K.Buyer \/ p2 = K.Verif).
    { destruct (participant_dec p2 K.Seller) as [->|H1]; [simpl in HS, HB, HV, HE; kd_bad_tx Hnr|].
      destruct (participant_dec p2 K.Buyer) as [->|H2]; [left; reflexivity|].
      destruct (participant_dec p2 K.Verif) as [->|H3]; [right; reflexivity|].
      destruct (participant_dec p2 Env) as [->|H4]; [destruct e_st; simpl in HS, HE; kd_bad_tx Hnr|].
      exfalso; apply Hpres; exact (Hnone p2 H1 H2 H3 H4). }
    assert (Hin_s : In (q_s, K.Seller, KW_Key (S_key j)) slots).
    { pose proof (Hslot_k j q_s Hnth_j) as Hs.
      unfold key_owner in Hs; rewrite Nat.ltb_irrefl in Hs; exact Hs. }
    apply In_nth_error in Hin_s as [ks Hks].
    pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) ks q_s K.Seller _ Hks)) as Hqs_lk.
    assert (Habsurd_nil : forall (s_post : session), s_post Env = Some K.P_E -> unfoldM s_post s' ->
      la = nil /\ equivalent s' (snd end_state) /\ fst end_state = qs' /\ r2 = 1%R -> False).
    { intros s_post HpE Hunf [_ [Heq _]].
      pose proof (unfoldM_lookup_nonrec s_post s' Env K.P_E Hunf HpE (proc_E_nonrec E_wait)) as Hs'E.
      rewrite <- (equivalent_lookup _ _ _ Heq) in Hs'E.
      destruct (Hfin Env _ Hs'E) as [lz Hp]; pose proof (precongP_nonrec _ _ Hp (proc_E_nonrec E_wait)) as Hbad; discriminate. }
    set (s_st' := if j <? 7 then S_qow (S j) else S_done).
    assert (Hproc_s' : S_tail k0 k1 (S j) = proc_S k0 k1 s_st').
    { unfold s_st'; do 8 (destruct j as [|j]; [reflexivity|]); lia. }
    assert (Hrq' : kd_rem_qow s_st' = rq) by (unfold s_st'; do 8 (destruct j as [|j]; [simpl in Hrq |- *; lia | ]); lia).
    destruct Hp2_cases as [->| ->].
    - (* Seller -> Buyer: forces j < 4, b_st = B_recv j, v_st = V_recv 0 *)
      assert (Hj4 : j < 4).
      { destruct (Nat.lt_ge_cases j 4) as [Hlt|Hge]; [exact Hlt|].
        exfalso; unfold S_dst in HS; assert (E : j <? 4 = false) by (apply Nat.ltb_ge; exact Hge); rewrite E in HS.
        destruct b_st; simpl in HB;
          try (destruct j0 as [|[|[|[|?]]]]; simpl in HB, Hb_sync; try lia; kd_bad_tx Hnr);
          try (destruct idx as [|[|[|?]]]; simpl in HB; kd_bad_tx Hnr);
          try (destruct rem as [|[]]; simpl in HB; kd_bad_tx Hnr);
          try kd_bad_tx Hnr. }
      assert (Hb_eq : b_st = B_recv j)
        by (destruct b_st; simpl in Hb_sync; [destruct Hb_sync as [_ ->]; reflexivity | lia ..]).
      assert (Hv_eq : v_st = V_recv 0)
        by (destruct v_st; simpl in Hv_sync; [destruct Hv_sync as [_ [H| [-> _]]]; [lia|reflexivity] | lia ..]).
      subst b_st v_st; simpl in Hb_qs, Hv_qs; subst bqs vqs.
      unfold S_dst in HS; assert (Ej4 : j <? 4 = true) by (apply Nat.ltb_lt; exact Hj4); rewrite Ej4 in HS.
      set (b_st' := if j =? 3 then B_qs_newq 0 else B_recv (S j)).
      assert (HB_recv : exists lQ Q0, s K.Buyer = Some (p_recv K.Seller lQ) /\ header.onth 0 lQ = Some Q0 /\ subst_expression_in_process 0 0 (Val (QVal q_s)) Q0 = proc_B (QVal q_s :: b_env) b_st').
      { do 4 (destruct j as [|j]; [cbn [proc_B B_recv_tail] in HB; unfold K.P_B in HB; rewrite subst_env_proc_recv in HB; cbn [smap extendSlis K.l_PKey_B01 K.l_PKey_B02 K.l_PKey_B11 K.l_PKey_B12] in HB; eexists _, _; split; [exact HB | split; [reflexivity | unfold b_st'; cbn [Nat.eqb]; rewrite subst_proc_val_comm; reflexivity]] | ]); lia. }
      destruct HB_recv as [lQ [Q0 [HB_r [Hnth0 HQ0]]]].
      destruct (step_comm_Q_val qs s K.Seller K.Buyer l 0 v q_s qs' s' r1 _ _ HS HB_r Hstep)
        as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hqs' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
      rewrite Hqs_lk in Hlk; inversion Hlk; subst old idx.
      rewrite Hnth0 in Hnth; inversion Hnth; subst Q.
      set (s_post := insert (insert s K.Buyer (subst_expression_in_process 0 0 (Val (QVal q_s)) Q0)) K.Seller (S_tail k0 k1 (S j))).
      destruct (multistep_unfoldM_source qs' s_post s' la end_state r2 Hunf Htail) as [Hnil | Hms_post];
        [exfalso; eapply Habsurd_nil; [|exact Hunf | exact Hnil];
         unfold s_post; repeat rewrite insert_neq by discriminate; rewrite HE; exact (f_equal (fun e => Some (proc_E e)) (proj2 He_wait))|].
      set (slots' := firstn ks slots ++ (q_s, K.Buyer, KW_Key (S_key j)) :: skipn (S ks) slots).
      exists s_post; split; [|exact Hms_post].
      exists s_st', b_st', (V_recv 0), e_st, (QVal q_s :: b_env), v_env, slots', keys, None, None.
      apply kd_split_inv;
        [unfold s_post; rewrite insert_eq; exact (f_equal Some Hproc_s')
        |unfold s_post; rewrite insert_neq by discriminate; rewrite insert_eq; exact (f_equal Some HQ0)
        |unfold s_post; repeat rewrite insert_neq by discriminate; exact HV
        |unfold s_post; repeat rewrite insert_neq by discriminate; exact HE
        |intros pt H1 H2 H3 H4; unfold s_post; repeat rewrite insert_neq by congruence; exact (Hnone pt H1 H2 H3 H4)
        |exact Hrq'
        |exact (slots_transfer_ok qs0 qs qs' slots ks q_s K.Seller K.Buyer _ Hok Hks Hdim1 Hqs' Hneq1)
        |destruct Hqamp as [c [Hdim' [Hc Hamp]]];
           let Hdim_new := fresh "Hdim_new" in
           assert (Hdim_new : qstate_dim qs' = qstate_dim qs0 + length slots') by (unfold slot_entry in *; unfold slots'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; assert (ks < length slots) by (apply nth_error_Some; congruence); lia);
           unfold kd_qamp; cbv zeta; exists c, Hdim_new; split; [exact Hc|intro g];
           rewrite (amp_transport_state_vector _ _ Hdim_new);
           rewrite <- (amp_transport_state_vector _ _ Hdim1), Hamp1;
           rewrite <- (amp_transport_state_vector _ _ Hdim'), Hamp; unfold slots'; cbn [qs_factor]; f_equal; f_equal; f_equal; symmetry; exact (slot_prod_update_owner k0 k1 (qstate_dim qs0) slots ks q_s K.Seller K.Buyer _ None None g Hks)
        |exact Hnd_k
        |unfold s_st'; destruct (j <? 7) eqn:E; [apply Nat.ltb_lt in E; split; lia | apply Nat.ltb_ge in E; lia]
        |do 4 (destruct j as [|j];
           [simpl in Hb_e |- *; subst b_env; unfold b_st'; simpl;
            rewrite (nth_of_nth_error _ keys _ _ q_s Hnth_j); reflexivity | ]); lia
        |exact Hv_e
        |unfold b_st', s_st'; assert (E7 : j <? 7 = true) by (apply Nat.ltb_lt; lia); rewrite E7; do 4 (destruct j as [|j]; [simpl; auto | ]); lia
        |unfold s_st'; assert (E7 : j <? 7 = true) by (apply Nat.ltb_lt; lia); rewrite E7; simpl; split; [lia | do 4 (destruct j as [|j]; [(left; lia) || (right; split; [reflexivity | lia]) | ]); lia]
        |unfold b_st'; do 4 (destruct j as [|j]; [simpl; try exact Logic.I; lia | ]); lia
        |exact Logic.I
        |exact Hsent
        |unfold b_st'; do 4 (destruct j as [|j]; [simpl; (reflexivity || (split; [lia | reflexivity])) | ]); lia
        |reflexivity | exact Logic.I
        |intros k qk Hk; assert (Hkl : k <= j) by (assert (k < length keys) by (apply nth_error_Some; congruence); lia);
           destruct (Nat.eq_dec k j) as [->|Hne];
           [rewrite Hnth_j in Hk; inversion Hk; subst qk; unfold slots'; apply in_or_app; right; left;
            unfold key_owner, s_st', b_st'; assert (E7 : j <? 7 = true) by (apply Nat.ltb_lt; lia); rewrite E7; simpl;
            assert (Ej : j <? S j = true) by (apply Nat.ltb_lt; lia); rewrite Ej; simpl; do 4 (destruct j as [|j]; [reflexivity | ]); lia
           |assert (Hqne : qk <> q_s) by exact (nth_error_keys_ne keys k j qk q_s Hnd_k Hne Hk Hnth_j);
            pose proof (Hslot_k k qk Hk) as Hs;
            assert (Hown : key_owner k s_st' b_st' (V_recv 0) = key_owner k (S_send j q_s) (B_recv j) (V_recv 0))
              by (unfold key_owner, s_st', b_st'; assert (E7 : j <? 7 = true) by (apply Nat.ltb_lt; lia); rewrite E7;
                  assert (Ek1 : k <? j = true) by (apply Nat.ltb_lt; lia); assert (Ek2 : k <? S j = true) by (apply Nat.ltb_lt; lia);
                  rewrite Ek1, Ek2; simpl; do 4 (destruct k as [|k]; [do 4 (destruct j as [|j]; [try lia; reflexivity | ]); lia | ]); lia);
            rewrite Hown; rewrite (slots_split_at slots ks _ Hks) in Hs; unfold slots';
            apply in_app_or in Hs as [Ha|[He|Hb]]; apply in_or_app; [left; exact Ha | inversion He; congruence | right; right; exact Hb]]
        |intros q o wk Hin; unfold slots' in Hin; apply in_app_or in Hin as [Ha|[He|Hb]];
           [assert (Hold : In (q, o, wk) slots) by (rewrite (slots_split_at slots ks _ Hks); apply in_or_app; left; exact Ha);
            destruct (Hslot_inv q o wk Hold) as [[k [Hkk [Ho Hw]]]|[[? [Hbad _]]|[? [Hbad _]]]]; try discriminate;
            assert (Hne : k <> j) by (intro; subst k; rewrite Hnth_j in Hkk; inversion Hkk; subst q;
              pose proof (proj1 (proj2 Hok)) as Hnd_s; rewrite (slots_split_at slots ks _ Hks), map_app in Hnd_s; simpl in Hnd_s;
              exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd_s) (in_or_app _ _ _ (or_introl (in_map (fun '(qx, _, _) => qx) (firstn ks slots) _ Ha)))));
            left; exists k; split; [exact Hkk|split; [|exact Hw]];
            rewrite Ho; unfold key_owner, s_st', b_st'; assert (E7 : j <? 7 = true) by (apply Nat.ltb_lt; lia); rewrite E7;
            assert (Hkj : k < j) by (assert (k < length keys) by (apply nth_error_Some; congruence); lia);
            assert (Ek1 : k <? j = true) by (apply Nat.ltb_lt; lia); assert (Ek2 : k <? S j = true) by (apply Nat.ltb_lt; lia);
            rewrite Ek1, Ek2; simpl; do 4 (destruct k as [|k]; [do 4 (destruct j as [|j]; [try lia; reflexivity|]); lia | ]); lia
           |inversion He; subst q o wk; left; exists j; split; [exact Hnth_j|split; [|reflexivity]];
            unfold key_owner, s_st', b_st'; assert (E7 : j <? 7 = true) by (apply Nat.ltb_lt; lia); rewrite E7; simpl;
            assert (Ej : j <? S j = true) by (apply Nat.ltb_lt; lia); rewrite Ej; simpl; do 4 (destruct j as [|j]; [reflexivity|]); lia
           |assert (Hold : In (q, o, wk) slots) by (rewrite (slots_split_at slots ks _ Hks); apply in_or_app; right; right; exact Hb);
            destruct (Hslot_inv q o wk Hold) as [[k [Hkk [Ho Hw]]]|[[? [Hbad _]]|[? [Hbad _]]]]; try discriminate;
            assert (Hne : k <> j) by (intro; subst k; rewrite Hnth_j in Hkk; inversion Hkk; subst q;
              pose proof (proj1 (proj2 Hok)) as Hnd_s; rewrite (slots_split_at slots ks _ Hks), map_app in Hnd_s; simpl in Hnd_s;
              exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd_s) (in_or_app _ _ _ (or_intror (in_map (fun '(qx, _, _) => qx) (skipn (S ks) slots) _ Hb)))));
            left; exists k; split; [exact Hkk|split; [|exact Hw]];
            rewrite Ho; unfold key_owner, s_st', b_st'; assert (E7 : j <? 7 = true) by (apply Nat.ltb_lt; lia); rewrite E7;
            assert (Hkj : k < j) by (assert (k < length keys) by (apply nth_error_Some; congruence); lia);
            assert (Ek1 : k <? j = true) by (apply Nat.ltb_lt; lia); assert (Ek2 : k <? S j = true) by (apply Nat.ltb_lt; lia);
            rewrite Ek1, Ek2; simpl; do 4 (destruct k as [|k]; [do 4 (destruct j as [|j]; [try lia; reflexivity|]); lia | ]); lia]
        |unfold slot_entry in *; unfold slots'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; assert (ks < length slots) by (apply nth_error_Some; congruence); lia].
    - (* Seller -> Verif: forces 4 <= j < 8, v_st = V_recv (j - 4) *)
      assert (Hj4 : 4 <= j).
      { destruct (Nat.lt_ge_cases j 4) as [Hlt|Hge]; [|exact Hge].
        exfalso; unfold S_dst in HS; assert (E : j <? 4 = true) by (apply Nat.ltb_lt; exact Hlt); rewrite E in HS.
        destruct v_st; simpl in HV;
          try (destruct j0 as [|[|[|[|?]]]]; simpl in HV, Hv_sync; try lia; kd_bad_tx Hnr);
          try (destruct idx as [|[|[|?]]]; simpl in HV; kd_bad_tx Hnr);
          try (destruct rem as [|[]]; simpl in HV; kd_bad_tx Hnr);
          try kd_bad_tx Hnr. }
      assert (Hv_eq : v_st = V_recv (j - 4))
        by (destruct v_st; simpl in Hv_sync; [destruct Hv_sync as [_ [H|[_ Hbad]]]; [f_equal; lia | lia] | lia ..]).
      subst v_st; simpl in Hv_qs; subst vqs.
      unfold S_dst in HS; assert (Ej4 : j <? 4 = false) by (apply Nat.ltb_ge; exact Hj4); rewrite Ej4 in HS.
      set (v_st' := if j =? 7 then V_qs_newq 0 else V_recv (S (j - 4))).
      assert (HV_recv : exists lQ Q0, s K.Verif = Some (p_recv K.Seller lQ) /\ header.onth 0 lQ = Some Q0 /\ subst_expression_in_process 0 0 (Val (QVal q_s)) Q0 = proc_V (QVal q_s :: v_env) v_st').
      { do 8 (destruct j as [|j]; [lia || (cbn [Nat.sub proc_V V_recv_tail] in HV; unfold K.P_V in HV; rewrite subst_env_proc_recv in HV; cbn [smap extendSlis K.l_PKey_V03 K.l_PKey_V04 K.l_PKey_V13 K.l_PKey_V14] in HV; eexists _, _; split; [exact HV | split; [reflexivity | unfold v_st'; cbn [Nat.eqb Nat.sub]; rewrite subst_proc_val_comm; reflexivity]]) | ]); lia. }
      destruct HV_recv as [lQ [Q0 [HV_r [Hnth0 HQ0]]]].
      destruct (step_comm_Q_val qs s K.Seller K.Verif l 0 v q_s qs' s' r1 _ _ HS HV_r Hstep)
        as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hqs' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
      rewrite Hqs_lk in Hlk; inversion Hlk; subst old idx.
      rewrite Hnth0 in Hnth; inversion Hnth; subst Q.
      set (s_post := insert (insert s K.Verif (subst_expression_in_process 0 0 (Val (QVal q_s)) Q0)) K.Seller (S_tail k0 k1 (S j))).
      destruct (multistep_unfoldM_source qs' s_post s' la end_state r2 Hunf Htail) as [Hnil | Hms_post];
        [exfalso; eapply Habsurd_nil; [|exact Hunf | exact Hnil];
         unfold s_post; repeat rewrite insert_neq by discriminate; rewrite HE; exact (f_equal (fun e => Some (proc_E e)) (proj2 He_wait))|].
      set (slots' := firstn ks slots ++ (q_s, K.Verif, KW_Key (S_key j)) :: skipn (S ks) slots).
      exists s_post; split; [|exact Hms_post].
      exists s_st', b_st, v_st', e_st, b_env, (QVal q_s :: v_env), slots', keys, bqs, None.
      apply kd_split_inv;
        [unfold s_post; rewrite insert_eq; exact (f_equal Some Hproc_s')
        |unfold s_post; repeat rewrite insert_neq by discriminate; exact HB
        |unfold s_post; rewrite insert_neq by discriminate; rewrite insert_eq; exact (f_equal Some HQ0)
        |unfold s_post; repeat rewrite insert_neq by discriminate; exact HE
        |intros pt H1 H2 H3 H4; unfold s_post; repeat rewrite insert_neq by congruence; exact (Hnone pt H1 H2 H3 H4)
        |exact Hrq'
        |exact (slots_transfer_ok qs0 qs qs' slots ks q_s K.Seller K.Verif _ Hok Hks Hdim1 Hqs' Hneq1)
        |destruct Hqamp as [c [Hdim' [Hc Hamp]]];
           let Hdim_new := fresh "Hdim_new" in
           assert (Hdim_new : qstate_dim qs' = qstate_dim qs0 + length slots') by (unfold slot_entry in *; unfold slots'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; assert (ks < length slots) by (apply nth_error_Some; congruence); lia);
           unfold kd_qamp; cbv zeta; exists c, Hdim_new; split; [exact Hc|intro g];
           rewrite (amp_transport_state_vector _ _ Hdim_new);
           rewrite <- (amp_transport_state_vector _ _ Hdim1), Hamp1;
           rewrite <- (amp_transport_state_vector _ _ Hdim'), Hamp;
           assert (Hqf_eq : forall o, qs_factor k0 k1 (qstate_dim qs0) slots' o g = qs_factor k0 k1 (qstate_dim qs0) slots o g);
           [ intro o; destruct o as [a|]; [|reflexivity]; unfold qs_factor, slots';
             assert (Hidx : forall r, slot_idx_opt (firstn ks slots ++ (q_s, K.Verif, KW_Key (S_key j)) :: skipn (S ks) slots) r = slot_idx_opt slots r)
               by (intro r; exact (slot_idx_opt_update_owner slots ks q_s K.Seller K.Verif _ r Hks));
             rewrite !Hidx; reflexivity
           | rewrite !Hqf_eq; unfold slots'; f_equal; f_equal; f_equal; symmetry; exact (slot_prod_update_owner k0 k1 (qstate_dim qs0) slots ks q_s K.Seller K.Verif _ bqs None g Hks) ]
        |exact Hnd_k
        |unfold s_st'; destruct (j <? 7) eqn:E; [apply Nat.ltb_lt in E; split; lia | apply Nat.ltb_ge in E; lia]
        |exact Hb_e
        |do 8 (destruct j as [|j];
           [try lia; simpl in Hv_e |- *; subst v_env; unfold v_st'; simpl;
            rewrite (nth_of_nth_error _ keys _ _ q_s Hnth_j); reflexivity | ]); lia
        |destruct b_st; simpl in Hb_sync |- *; try (exfalso; lia); unfold s_st'; (destruct (j <? 7); [lia | exact Logic.I])
        |unfold v_st', s_st'; do 8 (destruct j as [|j]; [lia || (simpl; exact Logic.I || (split; [lia | left; lia])) | ]); lia
        |destruct b_st as [| idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | ]; simpl in Hbv_sync |- *;
           try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hbv_sync |- *;
           try exact Logic.I; try discriminate; try (destruct Hbv_sync; discriminate); try lia;
           unfold v_st'; do 8 (destruct j as [|j]; [try lia; simpl; lia | ]); lia
        |unfold v_st'; do 8 (destruct j as [|j]; [try lia; simpl; try exact Logic.I;
           destruct b_st as [j0 | idx0 | idx0 ? ? ? ? ? | idx0 ? ? ? | | | | | | | | ]; simpl in Hb_sync, Hbv_sync |- *;
           try (destruct Hb_sync; lia); try (destruct idx0 as [|[|[|[|?]]]]); simpl in Hbv_sync |- *;
           try (destruct Hb_qs; lia); try (destruct Hbv_sync; discriminate); try discriminate; try lia | ]); lia
        |destruct sent_ok; [destruct Hsent as [Hbad _]; discriminate | split; [unfold v_st'; destruct (j =? 7); discriminate | exact (proj2 Hsent)]]
        |destruct b_st; try exact Hb_qs; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; try assumption;
           rewrite (slots_split_at slots ks _ Hks) in *; unfold slots';
           match goal with H : In (?qx, K.Buyer, ?wkx) _ |- In (?qx, K.Buyer, ?wkx) _ =>
             apply in_app_or in H as [Ha|[He|Hb]]; apply in_or_app; [left; exact Ha | inversion He | right; right; exact Hb]
           end
        |unfold v_st'; do 8 (destruct j as [|j]; [lia || (simpl; (reflexivity || (split; [lia | reflexivity]))) | ]); lia
        |destruct bqs; exact Logic.I
        |intros k qk Hk; assert (Hkl : k <= j) by (assert (k < length keys) by (apply nth_error_Some; congruence); lia);
           destruct (Nat.eq_dec k j) as [->|Hne];
           [rewrite Hnth_j in Hk; inversion Hk; subst qk; unfold slots'; apply in_or_app; right; left;
            unfold s_st', v_st'; rewrite (key_owner_S_verif_eq j b_st ltac:(lia)); reflexivity
           |pose proof (Hslot_k k qk Hk) as Hs;
            assert (Hown' : key_owner k s_st' b_st v_st' = key_owner k (S_send j q_s) b_st (V_recv (j - 4)))
              by (unfold s_st', v_st'; exact (key_owner_S_verif_step k j q_s b_st ltac:(lia) ltac:(lia)));
            rewrite Hown'; rewrite (slots_split_at slots ks _ Hks) in Hs; unfold slots';
            apply in_app_or in Hs as [Ha|[He|Hb]]; apply in_or_app; [left; exact Ha | inversion He; exfalso; exact (nth_error_keys_ne keys k j qk q_s Hnd_k Hne Hk Hnth_j ltac:(congruence)) | right; right; exact Hb]]
        |intros q o wk Hin; unfold slots' in Hin; apply in_app_or in Hin as [Ha|[He|Hb]];
           [assert (Hold : In (q, o, wk) slots) by (rewrite (slots_split_at slots ks _ Hks); apply in_or_app; left; exact Ha);
            destruct (Hslot_inv q o wk Hold) as [[k [Hkk [Ho Hw]]]|[Hba|[? [Hbad _]]]]; [|right; left; exact Hba|discriminate];
            assert (Hne : k <> j) by (intro; subst k; rewrite Hnth_j in Hkk; inversion Hkk; subst q;
              pose proof (proj1 (proj2 Hok)) as Hnd_s; rewrite (slots_split_at slots ks _ Hks), map_app in Hnd_s; simpl in Hnd_s;
              exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd_s) (in_or_app _ _ _ (or_introl (in_map (fun '(qx, _, _) => qx) (firstn ks slots) _ Ha)))));
            left; exists k; split; [exact Hkk|split; [|exact Hw]];
            rewrite Ho; assert (Hkj : k < j) by (assert (k < length keys) by (apply nth_error_Some; congruence); lia);
            unfold s_st', v_st'; symmetry; exact (key_owner_S_verif_step k j q_s b_st ltac:(lia) Hkj)
           |inversion He; subst q o wk; left; exists j; split; [exact Hnth_j|split; [|reflexivity]];
            unfold s_st', v_st'; symmetry; exact (key_owner_S_verif_eq j b_st ltac:(lia))
           |assert (Hold : In (q, o, wk) slots) by (rewrite (slots_split_at slots ks _ Hks); apply in_or_app; right; right; exact Hb);
            destruct (Hslot_inv q o wk Hold) as [[k [Hkk [Ho Hw]]]|[Hba|[? [Hbad _]]]]; [|right; left; exact Hba|discriminate];
            assert (Hne : k <> j) by (intro; subst k; rewrite Hnth_j in Hkk; inversion Hkk; subst q;
              pose proof (proj1 (proj2 Hok)) as Hnd_s; rewrite (slots_split_at slots ks _ Hks), map_app in Hnd_s; simpl in Hnd_s;
              exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd_s) (in_or_app _ _ _ (or_intror (in_map (fun '(qx, _, _) => qx) (skipn (S ks) slots) _ Hb)))));
            left; exists k; split; [exact Hkk|split; [|exact Hw]];
            rewrite Ho; assert (Hkj : k < j) by (assert (k < length keys) by (apply nth_error_Some; congruence); lia);
            unfold s_st', v_st'; symmetry; exact (key_owner_S_verif_step k j q_s b_st ltac:(lia) Hkj)]
        |unfold slot_entry in *; unfold slots'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; assert (ks < length slots) by (apply nth_error_Some; congruence); lia].
  Qed.

  Lemma option_some_inj {A : Type} (x y : A) : Some x = Some y -> x = y.
  Proof. congruence. Qed.

  Lemma kd_step_tx_bv : forall qs0 k0 k1 sent_ok rq qs (s : session) (qs' : quantum_state) (s' : session) r1 p1 p2 l v,
    (forall pt P, s pt = Some P -> forall R, P <> p_rec R) ->
    ((p1 = K.Buyer /\ p2 = K.Verif) \/ (p1 = K.Verif /\ p2 = K.Buyer)) ->
    kd_inv qs0 k0 k1 sent_ok rq qs s ->
    step (qs, s) (Transmit p1 p2 l v) (qs', s') r1 ->
    kd_inv qs0 k0 k1 sent_ok rq qs' s'.
  Proof.
    intros qs0 k0 k1 sent_ok rq qs s qs' s' r1 p1 p2 l v Hnr Hdir Hinv Hstep.
    destruct Hinv as [s_st [b_st [v_st [e_st [b_env [v_env [slots [keys [bqs [vqs
      [HS [HB [HV [HE [Hnone [Hrq [Hok [Hqamp [Hnd_k [Hs_c [Hb_e [Hv_e [Hb_sync [Hv_sync
      [Hbv_sync [Hvb_sync [Hsent [Hb_qs [Hv_qs [Hdisj_bv [Hslot_k [Hslot_inv Hlen_s]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    assert (Hlen8_of_v : v_st = V_recv_b0 \/ v_st = V_recv_b1 \/ v_st = V_send_k0 \/ v_st = V_send_k1 \/ v_st = V_recv_ok ->
      length keys = 8 /\ match s_st with S_done => True | _ => False end).
    { intros Hvv; destruct s_st; simpl in Hv_sync; destruct Hvv as [->|[->|[->|[->| ->]]]]; simpl in Hv_sync; try lia; exact (conj Hs_c Logic.I). }
    assert (Htransfer_inv : forall (k_idx : nat) (q_m : qubit_reference) (o_from o_to : participant)
        (b_st' : B_stage) (v_st' : V_stage) (b_env' v_env' : list value) ks (Hdim1 : qstate_dim qs' = qstate_dim qs),
      nth_error keys k_idx = Some q_m ->
      nth_error slots ks = Some (q_m, o_from, KW_Key (S_key k_idx)) ->
      qstate_map qs' q_m = Some (o_to, qstate_dim qs0 + ks) ->
      (forall r, r <> q_m -> qstate_map qs' r = qstate_map qs r) ->
      (forall g, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g = amp (qstate_dim qs) (qstate_vec qs) g) ->
      bqs = None -> vqs = None ->
      key_owner k_idx s_st b_st' v_st' = o_to ->
      (forall k, k < length keys -> k <> k_idx -> key_owner k s_st b_st' v_st' = key_owner k s_st b_st v_st) ->
      s' K.Seller = Some (proc_S k0 k1 s_st) ->
      s' K.Buyer = Some (proc_B b_env' b_st') ->
      s' K.Verif = Some (proc_V v_env' v_st') ->
      s' Env = Some (proc_E e_st) ->
      (forall pt, pt <> K.Seller -> pt <> K.Buyer -> pt <> K.Verif -> pt <> Env -> s' pt = None) ->
      b_env_keys_ok keys b_st' b_env' ->
      v_env_keys_ok keys v_st' v_env' ->
      (match b_st' with B_recv j => j < 4 /\ (match s_st with S_qow j0 | S_send j0 _ => j = j0 | S_done => False end) | _ => match s_st with S_qow j0 | S_send j0 _ => 4 <= j0 | S_done => True end end) ->
      (match v_st' with V_recv j => j < 4 /\ (match s_st with S_qow j0 | S_send j0 _ => 4 + j = j0 \/ (j = 0 /\ j0 < 4) | S_done => False end) | _ => match s_st with S_qow j0 | S_send j0 _ => 8 <= j0 | S_done => True end end) ->
      (match b_st' with B_qs_newq 0 | B_qs_run 0 _ _ _ _ _ | B_qs_meas 0 _ _ _ | B_qs_newq 1 | B_qs_run 1 _ _ _ _ _ | B_qs_meas 1 _ _ _ | B_if0 | B_send_k0 => v_stage_rank v_st' <= 10 | B_send_k1 => v_st' = V_recv_b1 | B_recv_v0 => v_st' = V_if0 \/ v_st' = V_send_k0 | B_recv_v1 => v_st' = V_send_k1 | B_qs_newq 2 | B_qs_run 2 _ _ _ _ _ | B_qs_meas 2 _ _ _ | B_qs_newq 3 | B_qs_run 3 _ _ _ _ _ | B_qs_meas 3 _ _ _ | B_if1 | B_send_ok => v_st' = V_recv_ok | B_done => v_stage_rank v_st' >= 16 | _ => True end) ->
      (match v_st' with V_qs_newq 0 | V_qs_run 0 _ _ _ _ _ | V_qs_meas 0 _ _ _ | V_qs_newq 1 | V_qs_run 1 _ _ _ _ _ | V_qs_meas 1 _ _ _ | V_recv_b0 => b_stage_rank b_st' <= 11 | V_recv_b1 => b_st' = B_send_k1 | V_if0 | V_send_k0 => b_st' = B_recv_v0 | V_send_k1 => b_st' = B_recv_v1 | V_recv_ok => b_stage_rank b_st' >= 15 /\ b_stage_rank b_st' <= 22 | V_qs_newq 2 | V_qs_run 2 _ _ _ _ _ | V_qs_meas 2 _ _ _ | V_qs_newq 3 | V_qs_run 3 _ _ _ _ _ | V_qs_meas 3 _ _ _ | V_if1 | V_send_env | V_done => b_st' = B_done | _ => True end) ->
      v_st <> V_done ->
      v_st' <> V_done ->
      (match b_st' with B_qs_newq idx => idx < 4 | B_qs_run _ _ _ _ _ _ | B_qs_meas _ _ _ _ => False | _ => True end) ->
      (match v_st' with V_qs_newq idx => idx < 4 | V_qs_run _ _ _ _ _ _ | V_qs_meas _ _ _ _ => False | _ => True end) ->
      kd_inv qs0 k0 k1 sent_ok rq qs' s').
    { intros k_idx q_m o_from o_to b_st' v_st' b_env' v_env' ks Hdim1 Hkn Hks Hqm' Hneq1 Hamp1 Hbq0 Hvq0 Hown_eq Hown_ne HS' HB' HV' HE' Hnone' Hbe' Hve' Hbs' Hvs' Hbvs' Hvbs' Hvne0 Hvne Hbn' Hvn'.
      set (slots' := firstn ks slots ++ (q_m, o_to, KW_Key (S_key k_idx)) :: skipn (S ks) slots).
      exists s_st, b_st', v_st', e_st, b_env', v_env', slots', keys, None, None.
      apply kd_split_inv;
        [exact HS' | exact HB' | exact HV' | exact HE' | exact Hnone' | exact Hrq
        |exact (slots_transfer_ok qs0 qs qs' slots ks q_m o_from o_to _ Hok Hks Hdim1 Hqm' Hneq1)
        |subst bqs vqs; destruct Hqamp as [c [Hdim' [Hc Hamp]]];
           let Hdim_new := fresh "Hdim_new" in
           assert (Hdim_new : qstate_dim qs' = qstate_dim qs0 + length slots') by (unfold slot_entry in *; unfold slots'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; assert (ks < length slots) by (apply nth_error_Some; congruence); lia);
           unfold kd_qamp; cbv zeta; exists c, Hdim_new; split; [exact Hc|intro g];
           rewrite (amp_transport_state_vector _ _ Hdim_new);
           rewrite <- (amp_transport_state_vector _ _ Hdim1), Hamp1;
           rewrite <- (amp_transport_state_vector _ _ Hdim'), Hamp; unfold slots'; cbn [qs_factor]; f_equal; f_equal; f_equal; symmetry; exact (slot_prod_update_owner k0 k1 (qstate_dim qs0) slots ks q_m o_from o_to _ None None g Hks)
        |exact Hnd_k | exact Hs_c | exact Hbe' | exact Hve' | exact Hbs' | exact Hvs' | exact Hbvs' | exact Hvbs'
        |destruct sent_ok; [destruct Hsent as [Hbad _]; exfalso; exact (Hvne0 Hbad) | split; [exact Hvne | exact (proj2 Hsent)]]
        |destruct b_st'; simpl in *; try contradiction; auto
        |destruct v_st'; simpl in *; try contradiction; auto
        |exact Logic.I
        |intros k qk Hk; destruct (Nat.eq_dec k k_idx) as [->|Hne];
           [rewrite Hkn in Hk; inversion Hk; subst qk; rewrite Hown_eq; unfold slots'; apply in_or_app; right; left; reflexivity
           |assert (Hkl : k < length keys) by (apply nth_error_Some; congruence);
            rewrite Hown_ne by assumption; pose proof (Hslot_k k qk Hk) as Hs;
            rewrite (slots_split_at slots ks _ Hks) in Hs; unfold slots'; apply in_app_or in Hs as [Ha|[He|Hb]]; apply in_or_app;
              [left; exact Ha | inversion He; exfalso; exact (nth_error_keys_ne keys k k_idx qk q_m Hnd_k Hne Hk Hkn ltac:(congruence)) | right; right; exact Hb]]
        |intros q o wk Hin; subst bqs vqs; unfold slots' in Hin; apply in_app_or in Hin as [Ha|[He|Hb]];
           [assert (Hold : In (q, o, wk) slots) by (rewrite (slots_split_at slots ks _ Hks); apply in_or_app; left; exact Ha);
            destruct (Hslot_inv q o wk Hold) as [[k [Hkk [Ho Hw]]]|[[? [Hbad _]]|[? [Hbad _]]]]; try discriminate;
            assert (Hne : k <> k_idx) by (intro; subst k; rewrite Hkn in Hkk; inversion Hkk; subst q;
              pose proof (proj1 (proj2 Hok)) as Hnd_s; rewrite (slots_split_at slots ks _ Hks), map_app in Hnd_s; simpl in Hnd_s;
              exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd_s) (in_or_app _ _ _ (or_introl (in_map (fun '(qx, _, _) => qx) (firstn ks slots) _ Ha)))));
            left; exists k; split; [exact Hkk|split; [rewrite Ho, <- Hown_ne by (try (apply nth_error_Some; congruence); exact Hne); reflexivity | exact Hw]]
           |inversion He; subst q o wk; left; exists k_idx; split; [exact Hkn|split; [symmetry; exact Hown_eq | reflexivity]]
           |assert (Hold : In (q, o, wk) slots) by (rewrite (slots_split_at slots ks _ Hks); apply in_or_app; right; right; exact Hb);
            destruct (Hslot_inv q o wk Hold) as [[k [Hkk [Ho Hw]]]|[[? [Hbad _]]|[? [Hbad _]]]]; try discriminate;
            assert (Hne : k <> k_idx) by (intro; subst k; rewrite Hkn in Hkk; inversion Hkk; subst q;
              pose proof (proj1 (proj2 Hok)) as Hnd_s; rewrite (slots_split_at slots ks _ Hks), map_app in Hnd_s; simpl in Hnd_s;
              exact (proj2 (Coq.Lists.List.NoDup_remove _ _ _ Hnd_s) (in_or_app _ _ _ (or_intror (in_map (fun '(qx, _, _) => qx) (skipn (S ks) slots) _ Hb)))));
            left; exists k; split; [exact Hkk|split; [rewrite Ho, <- Hown_ne by (try (apply nth_error_Some; congruence); exact Hne); reflexivity | exact Hw]]]
        |subst bqs vqs; unfold slot_entry in *; unfold slots'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; assert (ks < length slots) by (apply nth_error_Some; congruence); lia]. }
    destruct Hdir as [[-> ->]|[-> ->]].
    - (* Buyer -> Verif *)
      destruct b_st;
        try (destruct j as [|[|[|[|?]]]]; simpl in HB; kd_bad_tx Hnr);
        try (destruct idx as [|[|[|?]]]; simpl in HB; kd_bad_tx Hnr);
        try (destruct rem as [|[]]; simpl in HB; kd_bad_tx Hnr);
        try (simpl in HB; kd_bad_tx Hnr).
      + (* B_send_k0 -> V_recv_b0 *)
        destruct v_st; try (simpl in Hbv_sync; lia); try (destruct j as [|[|[|[|?]]]]; simpl in HV; kd_bad_tx Hnr); try (destruct idx as [|[|[|?]]]; simpl in HV; kd_bad_tx Hnr); try (destruct rem as [|[]]; simpl in HV; kd_bad_tx Hnr); try (simpl in HV; kd_bad_tx Hnr).
        destruct (Hlen8_of_v (or_introl eq_refl)) as [Hlen8 Hs_done]; destruct s_st; try contradiction.
        simpl in Hb_qs, Hv_qs; subst bqs vqs.
        unfold b_env_keys_ok in Hb_e; cbv beta iota zeta in Hb_e; unfold v_env_keys_ok in Hv_e; cbv beta iota zeta in Hv_e; destruct Hb_e as [qa1 [qa0 Hb_eq]]; destruct Hv_e as [va1 [va0 Hv_eq]].
        destruct (nth_error keys 0) as [q0|] eqn:Hk0; [|apply nth_error_None in Hk0; lia].
        assert (Hnth0 : nth 0 keys (match keys with h :: _ => h | nil => proj1_sig (fresh_qubit_reference nil) end) = q0)
          by exact (nth_of_nth_error _ keys 0 _ q0 Hk0).
        pose proof (Hslot_k 0 q0 Hk0) as Hs0; simpl in Hs0; apply In_nth_error in Hs0 as [ks Hks].
        pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) ks q0 K.Buyer _ Hks)) as Hq0_lk.
        cbn [proc_B] in HB; rewrite subst_env_proc_send in HB.
        assert (Hev_b : subst_env b_env 0 (Var 7) = Val (QVal q0)) by (rewrite Hb_eq; rewrite Hnth0; reflexivity).
        rewrite Hev_b in HB.
        cbn [proc_V V_tail_after_qs] in HV; rewrite subst_env_proc_recv in HV; cbn [smap extendSlis] in HV.
        destruct (step_comm_Q_val qs s K.Buyer K.Verif l K.l_ok v q0 qs' s' r1 _ _ HB HV Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hq0' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        cbn [header.onth K.l_ok] in Hnth; apply option_some_inj in Hnth; subst Q; rewrite Hq0_lk in Hlk; inversion Hlk; subst old idx.
        rewrite subst_proc_val_comm in Hunf.
        eapply Htransfer_inv with (k_idx := 0) (q_m := q0) (o_from := K.Buyer) (o_to := K.Verif) (b_st' := B_send_k1) (v_st' := V_recv_b1) (b_env' := b_env) (v_env' := QVal q0 :: v_env) (ks := ks) (Hdim1 := Hdim1);
          try assumption; try reflexivity; try discriminate; try exact Logic.I; try (exists qa1, qa0; exact Hb_eq);
          try (kd_unf_two K.Buyer K.Verif Hunf Hnr);
          try (kd_none Hstep Hnone).
        * intros k _ Hne; unfold key_owner; destruct k as [|[|[|[|[|[|[|[|?]]]]]]]]; simpl; congruence || reflexivity.
        * unfold v_env_keys_ok; cbv beta iota zeta; exists va1, va0; rewrite Hv_eq; rewrite Hnth0; reflexivity.
      + (* B_send_k1 -> V_recv_b1 *)
        subst v_st.
        destruct (Hlen8_of_v (or_intror (or_introl eq_refl))) as [Hlen8 Hs_done]; destruct s_st; try contradiction.
        simpl in Hb_qs, Hv_qs; subst bqs vqs.
        unfold b_env_keys_ok in Hb_e; cbv beta iota zeta in Hb_e; unfold v_env_keys_ok in Hv_e; cbv beta iota zeta in Hv_e; destruct Hb_e as [qa1 [qa0 Hb_eq]]; destruct Hv_e as [va1 [va0 Hv_eq]].
        destruct (nth_error keys 2) as [q2|] eqn:Hk2; [|apply nth_error_None in Hk2; lia].
        assert (Hnth2 : nth 2 keys (match keys with h :: _ => h | nil => proj1_sig (fresh_qubit_reference nil) end) = q2)
          by exact (nth_of_nth_error _ keys 2 _ q2 Hk2).
        pose proof (Hslot_k 2 q2 Hk2) as Hs2; simpl in Hs2; apply In_nth_error in Hs2 as [ks Hks].
        pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) ks q2 K.Buyer _ Hks)) as Hq2_lk.
        cbn [proc_B] in HB; rewrite subst_env_proc_send in HB.
        assert (Hev_b : subst_env b_env 0 (Var 5) = Val (QVal q2)) by (rewrite Hb_eq; rewrite Hnth2; reflexivity).
        rewrite Hev_b in HB.
        cbn [proc_V] in HV; rewrite subst_env_proc_recv in HV; cbn [smap extendSlis K.l_ok1] in HV.
        destruct (step_comm_Q_val qs s K.Buyer K.Verif l K.l_ok1 v q2 qs' s' r1 _ _ HB HV Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hq2' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        cbn [header.onth K.l_ok1] in Hnth; apply option_some_inj in Hnth; subst Q; rewrite Hq2_lk in Hlk; inversion Hlk; subst old idx.
        rewrite subst_proc_val_comm in Hunf.
        eapply Htransfer_inv with (k_idx := 2) (q_m := q2) (o_from := K.Buyer) (o_to := K.Verif) (b_st' := B_recv_v0) (v_st' := V_if0) (b_env' := b_env) (v_env' := QVal q2 :: v_env) (ks := ks) (Hdim1 := Hdim1);
          try assumption; try reflexivity; try discriminate; try exact Logic.I; try (exists qa1, qa0; exact Hb_eq);
          try (kd_unf_two K.Buyer K.Verif Hunf Hnr);
          try (kd_none Hstep Hnone).
        * intros k _ Hne; unfold key_owner; destruct k as [|[|[|[|[|[|[|[|?]]]]]]]]; simpl; congruence || reflexivity.
        * unfold v_env_keys_ok; cbv beta iota zeta; exists va1, va0; rewrite Hv_eq; rewrite Hnth2; reflexivity.
        * left; reflexivity.
      + (* B_send_ok -> V_recv_ok *)
        subst v_st.
        destruct (Hlen8_of_v (or_intror (or_intror (or_intror (or_intror eq_refl))))) as [Hlen8 Hs_done]; destruct s_st; try contradiction.
        simpl in Hb_qs, Hv_qs; subst bqs vqs.
        unfold b_env_keys_ok in Hb_e; cbv beta iota zeta in Hb_e; unfold v_env_keys_ok in Hv_e; cbv beta iota zeta in Hv_e; destruct Hb_e as [qa3 [qa2 [qa1 [qa0 Hb_eq]]]]; destruct Hv_e as [va1 [va0 Hv_eq]].
        cbn [proc_B] in HB; rewrite subst_env_proc_send in HB.
        assert (Hev_u : subst_env b_env 0 UNIT = Val (Primitives.Bool false)) by reflexivity.
        rewrite Hev_u in HB.
        cbn [proc_V] in HV; rewrite subst_env_proc_recv in HV; cbn [smap extendSlis] in HV.
        destruct (step_comm_C_val qs s K.Buyer K.Verif l K.l_ok v (Primitives.Bool false) qs' s' r1 _ _
          ltac:(intros ? Heq; discriminate) HB HV Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
        cbn [header.onth K.l_ok] in Hnth; apply option_some_inj in Hnth; subst Q qs'; rewrite subst_proc_val_comm in Hunf.
        exists S_done, B_done, (V_qs_newq 2), e_st, b_env, (Primitives.Bool false :: v_env), slots, keys, None, None.
        apply kd_split_inv;
          [kd_unf_two K.Buyer K.Verif Hunf Hnr | kd_unf_two K.Buyer K.Verif Hunf Hnr | kd_unf_two K.Buyer K.Verif Hunf Hnr | kd_unf_two K.Buyer K.Verif Hunf Hnr
          |kd_none Hstep Hnone | exact Hrq | exact Hok | exact Hqamp | exact Hnd_k | exact Hs_c
          |exists qa3, qa2, qa1, qa0; exact Hb_eq | exists va1, va0; rewrite Hv_eq; reflexivity
          |exact Logic.I | exact Logic.I | simpl; lia | reflexivity
          |destruct sent_ok; [destruct Hsent as [Hbad _]; discriminate | split; [discriminate | exact (proj2 Hsent)]]
          |reflexivity | split; [lia | reflexivity] | exact Logic.I
          |exact Hslot_k | exact Hslot_inv | exact Hlen_s].
    - (* Verif -> Buyer *)
      destruct v_st;
        try (destruct j as [|[|[|[|?]]]]; simpl in HV; kd_bad_tx Hnr);
        try (destruct idx as [|[|[|?]]]; simpl in HV; kd_bad_tx Hnr);
        try (destruct rem as [|[]]; simpl in HV; kd_bad_tx Hnr);
        try (simpl in HV; kd_bad_tx Hnr).
      + (* V_send_k0 -> B_recv_v0 *)
        subst b_st.
        destruct (Hlen8_of_v (or_intror (or_intror (or_introl eq_refl)))) as [Hlen8 Hs_done]; destruct s_st; try contradiction.
        simpl in Hb_qs, Hv_qs; subst bqs vqs.
        unfold b_env_keys_ok in Hb_e; cbv beta iota zeta in Hb_e; unfold v_env_keys_ok in Hv_e; cbv beta iota zeta in Hv_e; destruct Hb_e as [qa1 [qa0 Hb_eq]]; destruct Hv_e as [va1 [va0 Hv_eq]].
        destruct (nth_error keys 4) as [q4|] eqn:Hk4; [|apply nth_error_None in Hk4; lia].
        assert (Hnth4 : nth 4 keys (match keys with h :: _ => h | nil => proj1_sig (fresh_qubit_reference nil) end) = q4)
          by exact (nth_of_nth_error _ keys 4 _ q4 Hk4).
        pose proof (Hslot_k 4 q4 Hk4) as Hs4; simpl in Hs4; apply In_nth_error in Hs4 as [ks Hks].
        pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) ks q4 K.Verif _ Hks)) as Hq4_lk.
        cbn [proc_V] in HV; rewrite subst_env_proc_send in HV.
        assert (Hev_v : subst_env v_env 0 (Var 9) = Val (QVal q4)) by (rewrite Hv_eq; rewrite Hnth4; reflexivity).
        rewrite Hev_v in HV.
        cbn [proc_B] in HB; rewrite subst_env_proc_recv in HB; cbn [smap extendSlis] in HB.
        destruct (step_comm_Q_val qs s K.Verif K.Buyer l K.l_ok v q4 qs' s' r1 _ _ HV HB Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hq4' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        cbn [header.onth K.l_ok] in Hnth; apply option_some_inj in Hnth; subst Q; rewrite Hq4_lk in Hlk; inversion Hlk; subst old idx.
        rewrite subst_proc_val_comm in Hunf.
        eapply Htransfer_inv with (k_idx := 4) (q_m := q4) (o_from := K.Verif) (o_to := K.Buyer) (b_st' := B_recv_v1) (v_st' := V_send_k1) (b_env' := QVal q4 :: b_env) (v_env' := v_env) (ks := ks) (Hdim1 := Hdim1);
          try assumption; try reflexivity; try discriminate; try exact Logic.I; try (exists va1, va0; exact Hv_eq);
          try (kd_unf_two K.Verif K.Buyer Hunf Hnr);
          try (kd_none Hstep Hnone).
        * intros k _ Hne; unfold key_owner; destruct k as [|[|[|[|[|[|[|[|?]]]]]]]]; simpl; congruence || reflexivity.
        * unfold b_env_keys_ok; cbv beta iota zeta; exists qa1, qa0; rewrite Hb_eq; rewrite Hnth4; reflexivity.
      + (* V_send_k1 -> B_recv_v1 *)
        subst b_st.
        destruct (Hlen8_of_v (or_intror (or_intror (or_intror (or_introl eq_refl))))) as [Hlen8 Hs_done]; destruct s_st; try contradiction.
        simpl in Hb_qs, Hv_qs; subst bqs vqs.
        unfold b_env_keys_ok in Hb_e; cbv beta iota zeta in Hb_e; unfold v_env_keys_ok in Hv_e; cbv beta iota zeta in Hv_e; destruct Hb_e as [qa1 [qa0 Hb_eq]]; destruct Hv_e as [va1 [va0 Hv_eq]].
        destruct (nth_error keys 6) as [q6|] eqn:Hk6; [|apply nth_error_None in Hk6; lia].
        assert (Hnth6 : nth 6 keys (match keys with h :: _ => h | nil => proj1_sig (fresh_qubit_reference nil) end) = q6)
          by exact (nth_of_nth_error _ keys 6 _ q6 Hk6).
        pose proof (Hslot_k 6 q6 Hk6) as Hs6; simpl in Hs6; apply In_nth_error in Hs6 as [ks Hks].
        pose proof (proj2 (proj1 (proj2 (proj2 (proj2 Hok))) ks q6 K.Verif _ Hks)) as Hq6_lk.
        cbn [proc_V] in HV; rewrite subst_env_proc_send in HV.
        assert (Hev_v : subst_env v_env 0 (Var 7) = Val (QVal q6)) by (rewrite Hv_eq; rewrite Hnth6; reflexivity).
        rewrite Hev_v in HV.
        cbn [proc_B] in HB; rewrite subst_env_proc_recv in HB; cbn [smap extendSlis K.l_ok1] in HB.
        destruct (step_comm_Q_val qs s K.Verif K.Buyer l K.l_ok1 v q6 qs' s' r1 _ _ HV HB Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hq6' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        cbn [header.onth K.l_ok1] in Hnth; apply option_some_inj in Hnth; subst Q; rewrite Hq6_lk in Hlk; inversion Hlk; subst old idx.
        rewrite subst_proc_val_comm in Hunf.
        eapply Htransfer_inv with (k_idx := 6) (q_m := q6) (o_from := K.Verif) (o_to := K.Buyer) (b_st' := B_qs_newq 2) (v_st' := V_recv_ok) (b_env' := QVal q6 :: b_env) (v_env' := v_env) (ks := ks) (Hdim1 := Hdim1);
          try assumption; try reflexivity; try discriminate; try exact Logic.I; try (exists va1, va0; exact Hv_eq);
          try (kd_unf_two K.Verif K.Buyer Hunf Hnr);
          try (kd_none Hstep Hnone).
        * intros k _ Hne; unfold key_owner; destruct k as [|[|[|[|[|[|[|[|?]]]]]]]]; simpl; congruence || reflexivity.
        * unfold b_env_keys_ok; cbv beta iota zeta; exists qa1, qa0; rewrite Hb_eq; rewrite Hnth6; reflexivity.
        * simpl; lia.
        * lia.
  Qed.

  Lemma kd_step_tx_verif_env : forall qs0 k0 k1 sent_ok rq qs (s : session) (qs' : quantum_state) (s' : session) r1 l v,
    (forall pt P, s pt = Some P -> forall R, P <> p_rec R) ->
    kd_inv qs0 k0 k1 sent_ok rq qs s ->
    step (qs, s) (Transmit K.Verif Env l v) (qs', s') r1 ->
    l = K.l_ok /\ v = Primitives.Bool false /\ kd_inv qs0 k0 k1 true rq qs' s'.
  Proof.
    intros qs0 k0 k1 sent_ok rq qs s qs' s' r1 l v Hnr Hinv Hstep.
    destruct Hinv as [s_st [b_st [v_st [e_st [b_env [v_env [slots [keys [bqs [vqs
      [HS [HB [HV [HE [Hnone [Hrq [Hok [Hqamp [Hnd_k [Hs_c [Hb_e [Hv_e [Hb_sync [Hv_sync
      [Hbv_sync [Hvb_sync [Hsent [Hb_qs [Hv_qs [Hdisj_bv [Hslot_k [Hslot_inv Hlen_s]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct v_st;
      try (destruct j as [|[|[|[|?]]]]; simpl in HV; kd_bad_tx Hnr);
      try (destruct idx as [|[|[|?]]]; simpl in HV; kd_bad_tx Hnr);
      try (destruct rem as [|[]]; simpl in HV; kd_bad_tx Hnr);
      try (simpl in HV; kd_bad_tx Hnr).
    destruct e_st; simpl in HE; [|kd_bad_tx Hnr].
    subst vqs; unfold v_env_keys_ok in Hv_e; cbv beta iota zeta in Hv_e; destruct Hv_e as [qa3 [qa2 [qa1 [qa0 Hv_eq]]]].
    cbn [proc_V] in HV; rewrite subst_env_proc_send in HV.
    assert (Hev_u : subst_env v_env 0 UNIT = Val (Primitives.Bool false)) by reflexivity.
    rewrite Hev_u in HV.
    cbn [proc_E] in HE; unfold K.P_E in HE.
    destruct (step_comm_C_val qs s K.Verif Env l K.l_ok v (Primitives.Bool false) qs' s' r1 _ _
      ltac:(intros ? Heq; discriminate) HV HE Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
    simpl in Hnth; inversion Hnth; subst Q qs'.
    split; [reflexivity | split; [reflexivity|]].
    exists s_st, b_st, V_done, E_done, b_env, v_env, slots, keys, bqs, None.
    apply kd_split_inv;
      [kd_unf_two K.Verif Env Hunf Hnr | kd_unf_two K.Verif Env Hunf Hnr | kd_unf_two K.Verif Env Hunf Hnr | kd_unf_two K.Verif Env Hunf Hnr
      |kd_none Hstep Hnone | exact Hrq | exact Hok | exact Hqamp | exact Hnd_k | exact Hs_c
      |exact Hb_e | exists qa3, qa2, qa1, qa0; exact Hv_eq | exact Hb_sync | exact Hv_sync
      |rewrite Hvb_sync; simpl; lia | exact Hvb_sync | split; reflexivity | exact Hb_qs | reflexivity | destruct bqs; exact Logic.I
      |exact Hslot_k | exact Hslot_inv | exact Hlen_s].
  Qed.

  Lemma step_tx_neq : forall st1 p1 p2 l v st2 r,
    step st1 (Transmit p1 p2 l v) st2 r -> p1 <> p2.
  Proof.
    intros st1 p1 p2 l v st2 r H; remember (Transmit p1 p2 l v) as act eqn:Ha;
      revert p1 p2 l v Ha; induction H; intros pa pb la va Ha;
      try discriminate; inversion Ha; subst; try assumption; eauto.
  Qed.

  Lemma kd_inv_step :
    forall (qs0 : quantum_state) (k0 k1 : list bool) (rq : nat)
           (la : list action) (end_state : state) (pi : R)
           (sent_ok : bool) (qs : quantum_state) (s : session),
      kd_inv qs0 k0 k1 sent_ok rq qs s ->
      multistep (qs, s) la end_state pi ->
      finished (snd end_state) ->
      (sent_ok = false -> In (Transmit K.Verif Env K.l_ok (Primitives.Bool false)) la) /\
      ~ In (Transmit K.Verif Env K.l_abort (Primitives.Bool false)) la /\
      exists (Hdim : qstate_dim (fst end_state) = qstate_dim qs0 + 8)
             (dst_of : nat -> nat),
        (forall k, k < qstate_dim qs0 + 8 -> dst_of k < qstate_dim qs0 + 8) /\
        (forall r owner idx,
           qstate_map qs0 r = Some (owner, idx) ->
           qstate_map (fst end_state) r = Some (owner, idx) /\ dst_of idx = idx) /\
        @ray_equiv (2 ^ (qstate_dim qs0 + 8)) 1
          (transport_state_vector Hdim (qstate_vec (fst end_state)))
          (perm_vec dst_of
            (append_qubits_vec (qstate_vec qs0)
              (Q.qow_state k0 :: Q.qow_state k0 :: Q.qow_state k0 :: Q.qow_state k0 ::
               Q.qow_state k1 :: Q.qow_state k1 :: Q.qow_state k1 :: Q.qow_state k1 :: nil))).
  Proof.
    intros qs0 k0 k1 rq.
    induction rq as [rq IHq] using lt_wf_ind.
    induction la as [|act la IH];
      intros end_state pi sent_ok qs s Hinv Hms Hfin.
    - inversion Hms as [? ? s' Heq|]; subst.
      assert (Hinv' : kd_inv qs0 k0 k1 sent_ok rq qs s').
      { destruct Hinv as [s_st [b_st [v_st [e_st [b_env [v_env [slots [keys [bqs [vqs
          [HS [HB [HV [HE [Hnone Hrest]]]]]]]]]]]]]]].
        exists s_st, b_st, v_st, e_st, b_env, v_env, slots, keys, bqs, vqs.
        split; [rewrite (equivalent_lookup _ _ _ Heq); exact HS|].
        split; [rewrite (equivalent_lookup _ _ _ Heq); exact HB|].
        split; [rewrite (equivalent_lookup _ _ _ Heq); exact HV|].
        split; [rewrite (equivalent_lookup _ _ _ Heq); exact HE|].
        split; [intros pt H1 H2 H3 H4; rewrite (equivalent_lookup _ _ _ Heq); exact (Hnone pt H1 H2 H3 H4)|exact Hrest]. }
      destruct (kd_inv_post qs0 k0 k1 sent_ok rq qs s' Hinv' Hfin) as [Hst_t Hex].
      split; [intro Hc; congruence | split; [intro H; inversion H | exact Hex]].
    - pose proof Hinv as Hinv_full.
      destruct Hinv as [s_st Hinv_at].
      pose proof Hinv_at as Hinv_at0.
      destruct Hinv_at0 as [b_st [v_st [e_st [b_env [v_env [slots [keys [bqs [vqs
        [HS [HB [HV [HE [Hnone [Hrq [Hok [Hqamp [Hnd_k [Hs_c [Hb_e [Hv_e [Hb_sync [Hv_sync
        [Hbv_sync [Hvb_sync [Hsent [Hb_qs [Hv_qs [Hdisj_bv [Hslot_k [Hslot_inv Hlen_s]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
      assert (Hcase : (exists j, s_st = S_qow j) \/ (match s_st with S_qow _ => False | _ => True end))
        by (destruct s_st; [left; eexists; reflexivity | right; exact Logic.I | right; exact Logic.I]).
      destruct Hcase as [[j ->] | Hnot_qow].
      + (* Case 1: Seller is at S_qow j — pull Q.qow forward via Q.qow_multistep_elim *)
        destruct Hs_c as [Hj Hlen_k].
        cbn [proc_S] in HS; rewrite (S_tail_step k0 k1 j Hj) in HS.
        destruct (Q.qow_multistep_elim qs s K.Seller (if S_key j then k1 else k0)
          (p_send (S_dst j) 0 (Var 0) (S_tail k0 k1 (S j)))
          (act :: la) end_state pi HS Hms Hfin)
          as [q_new [qs' [la' [end_state' [pi' [[Hfresh [Hdim1 [Hq_lk [Hneq1 Hray1]]]] [Htx_eq [Hfin' [Hperm Hms']]]]]]]]].
        simpl in Hms'.
        set (slots' := slots ++ (q_new, K.Seller, KW_Key (S_key j)) :: nil).
        set (keys' := keys ++ q_new :: nil).
        set (s' := insert s K.Seller (proc_S k0 k1 (S_send j q_new))).
        assert (Hinv' : kd_inv qs0 k0 k1 sent_ok (7 - j) qs' s').
        { exists (S_send j q_new), b_st, v_st, e_st, b_env, v_env, slots', keys', bqs, vqs.
          destruct (slots_newq_ok qs0 qs qs' slots K.Seller q_new (KW_Key (S_key j)) Hok Hfresh Hdim1 Hq_lk Hneq1)
            as [Hok' [Hq0 Hnot_in_slots]].
          assert (Hnot_in_keys : ~ In q_new keys).
          { intro Hin; apply In_nth_error in Hin as [k Hk]; pose proof (Hslot_k k q_new Hk) as Hs.
            apply Hnot_in_slots; apply in_map_iff; exists (q_new, key_owner k (S_qow j) b_st v_st, KW_Key (S_key k)); auto. }
          assert (Hqamp' : kd_qamp qs0 k0 k1 qs' slots' bqs vqs).
          { destruct Hqamp as [c [Hdim_s [Hc Hamp]]].
            destruct (ray_equiv_amp_exists _ _ _ Hray1) as [cr [Hcr Hamp_r]].
            assert (Hdim_s' : qstate_dim qs' = qstate_dim qs0 + length slots') by (unfold slot_entry in *; unfold slots'; rewrite length_app; simpl; lia).
            unfold kd_qamp; cbv zeta; exists (cr * c)%C, Hdim_s'; split; [apply Cmult_neq_0; assumption|intro g].
            rewrite (amp_transport_state_vector _ _ Hdim_s').
            rewrite <- (amp_transport_state_vector _ _ Hdim1), Hamp_r, amp_kron_right_vec.
            rewrite <- (amp_transport_state_vector _ _ Hdim_s), Hamp.
            assert (Hni_b : slot_is_in_qs bqs q_new = false).
            { destruct b_st; simpl in Hb_qs; try (destruct Hb_qs as [_ ->]; reflexivity); try (subst bqs; reflexivity);
                repeat match goal with H : _ /\ _ |- _ => destruct H end; subst bqs; unfold slot_is_in_qs; simpl;
                repeat match goal with H : In (?x, ?o, ?wk) slots |- context [qr_dec q_new ?x] => destruct (qr_dec q_new x) as [->|]; [exfalso; apply Hnot_in_slots; apply in_map_iff; exists (x, o, wk); split; [reflexivity|exact H]|] end; reflexivity. }
            assert (Hni_v : slot_is_in_qs vqs q_new = false).
            { destruct v_st; simpl in Hv_qs; try (destruct Hv_qs as [_ ->]; reflexivity); try (subst vqs; reflexivity);
                repeat match goal with H : _ /\ _ |- _ => destruct H end; subst vqs; unfold slot_is_in_qs; simpl;
                repeat match goal with H : In (?x, ?o, ?wk) slots |- context [qr_dec q_new ?x] => destruct (qr_dec q_new x) as [->|]; [exfalso; apply Hnot_in_slots; apply in_map_iff; exists (x, o, wk); split; [reflexivity|exact H]|] end; reflexivity. }
            assert (Hsp_app : slot_prod k0 k1 (qstate_dim qs0) (slots ++ (q_new, K.Seller, KW_Key (S_key j)) :: nil) bqs vqs g =
              (slot_prod k0 k1 (qstate_dim qs0) slots bqs vqs g *
               (if S_key j then Q.qow_state k1 else Q.qow_state k0) (b2n (g (qstate_dim qs0 + length slots)%nat)) 0%nat)%C)
              by (apply slot_prod_app_key; rewrite Hni_b, Hni_v; reflexivity).
            assert (Hidx_app : forall r, r <> q_new -> slot_idx_opt (slots ++ (q_new, K.Seller, KW_Key (S_key j)) :: nil) r = slot_idx_opt slots r).
            { intros r Hne; clear - Hne; induction slots as [|[[qh oh] wh] tl IHsl]; simpl;
                [destruct (qr_dec r q_new); [contradiction | reflexivity]
                |destruct (qr_dec r qh); [reflexivity | rewrite IHsl; reflexivity]]. }
            assert (Hqf_ext : forall o, slot_is_in_qs o q_new = false ->
              qs_factor k0 k1 (qstate_dim qs0) (slots ++ (q_new, K.Seller, KW_Key (S_key j)) :: nil) o g =
              qs_factor k0 k1 (qstate_dim qs0) slots o g).
            { intros [a|] Hni; [|reflexivity]; unfold slot_is_in_qs in Hni;
              destruct (qr_dec q_new (aq_qa a)) as [|H1]; [discriminate|];
              destruct (qr_dec q_new (aq_q1 a)) as [|H2]; [discriminate|];
              destruct (qr_dec q_new (aq_q2 a)) as [|H3]; [discriminate|];
              unfold qs_factor; rewrite !Hidx_app by congruence; reflexivity. }
            unfold slots'; rewrite Hsp_app, (Hqf_ext bqs Hni_b), (Hqf_ext vqs Hni_v);
              replace (qstate_dim qs) with (qstate_dim qs0 + length slots) by lia; destruct (S_key j); lca. }
          assert (Hown_same : forall k, k < j -> key_owner k (S_send j q_new) b_st v_st = key_owner k (S_qow j) b_st v_st)
            by (intros k Hk; unfold key_owner; assert (E : k <? j = true) by (apply Nat.ltb_lt; exact Hk); rewrite E; reflexivity).
          assert (Hv_recv : exists jv, v_st = V_recv jv)
            by (destruct v_st; simpl in Hv_sync; try lia; eexists; reflexivity).
          assert (Hg_eq : forall k, k < length keys ->
            nth k (keys ++ q_new :: nil) (match keys ++ q_new :: nil with h :: _ => h | nil => proj1_sig (fresh_qubit_reference nil) end) =
            nth k keys (match keys with h :: _ => h | nil => proj1_sig (fresh_qubit_reference nil) end))
            by (intros k Hk; rewrite app_nth1 by exact Hk; apply nth_indep; exact Hk).
          destruct Hv_recv as [jv Hv_eq]; subst v_st; simpl in Hv_sync, Hbv_sync, Hvb_sync.
          apply kd_split_inv;
            [unfold s'; rewrite insert_eq; reflexivity
            |unfold s'; rewrite insert_neq by discriminate; exact HB
            |unfold s'; rewrite insert_neq by discriminate; exact HV
            |unfold s'; rewrite insert_neq by discriminate; exact HE
            |intros pt H1 H2 H3 H4; unfold s'; rewrite insert_neq by congruence; exact (Hnone pt H1 H2 H3 H4)
            |simpl; lia | exact Hok' | exact Hqamp'
            |unfold keys'; clear - Hnd_k Hnot_in_keys; induction keys; simpl in *; [constructor; auto | inversion Hnd_k; subst; constructor; [intro Hin; apply in_app_or in Hin as [?|[<-|[]]]; auto; apply Hnot_in_keys; left; reflexivity | apply IHkeys; [assumption | intro; apply Hnot_in_keys; right; assumption]]]
            |split; [exact Hj | split; [unfold keys'; rewrite length_app; simpl; lia | unfold keys'; rewrite nth_error_app2 by lia; rewrite Hlen_k, Nat.sub_diag; reflexivity]]
            |unfold b_env_keys_ok in *; unfold keys'; destruct b_st; simpl in Hb_sync, Hbv_sync; try discriminate; try (destruct Hbv_sync; discriminate); try (simpl in Hbv_sync; lia);
               [destruct j0 as [|[|[|[|?]]]]; try lia; cbv beta iota zeta in Hb_e |- *; try exact Hb_e; rewrite !Hg_eq by lia; exact Hb_e
               |assert (Hidx4 : idx < 4) by (destruct Hb_qs; assumption); destruct idx as [|[|[|[|?]]]]; simpl in Hbv_sync; try discriminate; try lia; cbv beta iota zeta in Hb_e |- *; repeat match type of Hb_e with ex _ => destruct Hb_e as [? Hb_e] end; repeat eexists; rewrite !Hg_eq by lia; exact Hb_e
               |assert (Hidx4 : idx < 4) by (destruct Hb_qs; assumption); destruct idx as [|[|[|[|?]]]]; simpl in Hbv_sync; try discriminate; try lia; cbv beta iota zeta in Hb_e |- *; repeat match type of Hb_e with ex _ => destruct Hb_e as [? Hb_e] end; repeat eexists; rewrite !Hg_eq by lia; exact Hb_e
               |assert (Hidx4 : idx < 4) by (destruct Hb_qs; assumption); destruct idx as [|[|[|[|?]]]]; simpl in Hbv_sync; try discriminate; try lia; cbv beta iota zeta in Hb_e |- *; repeat match type of Hb_e with ex _ => destruct Hb_e as [? Hb_e] end; repeat eexists; rewrite !Hg_eq by lia; exact Hb_e
               |cbv beta iota zeta in Hb_e |- *; repeat match type of Hb_e with ex _ => destruct Hb_e as [? Hb_e] end; repeat eexists; rewrite !Hg_eq by lia; exact Hb_e
               |cbv beta iota zeta in Hb_e |- *; repeat match type of Hb_e with ex _ => destruct Hb_e as [? Hb_e] end; repeat eexists; rewrite !Hg_eq by lia; exact Hb_e]
            |unfold v_env_keys_ok in *; unfold keys'; destruct jv as [|[|[|[|?]]]]; try lia; cbv beta iota zeta in Hv_e |- *; try exact Hv_e; rewrite !Hg_eq by lia; exact Hv_e
            |exact Hb_sync | exact Hv_sync | exact Hbv_sync | exact Hvb_sync | exact Hsent
            |destruct b_st; try exact Hb_qs;
               [destruct Hb_qs as [Hidx_b Hb_rest];
                destruct idx as [|[|[|[|?]]]]; simpl in Hbv_sync; try discriminate; try lia;
                (repeat match type of Hb_rest with _ /\ _ => destruct Hb_rest as [? Hb_rest] end;
                 cbv beta iota delta [Nat.eqb] in Hb_rest |- *; destruct Hb_rest as [Hx Hy];
                 repeat split; try assumption; try (unfold slots'; apply in_or_app; left; assumption);
                   [unfold keys'; rewrite app_nth1 by lia; exact Hx | unfold keys'; rewrite app_nth1 by lia; exact Hy])
               |destruct Hb_qs as [Hidx_b Hb_rest];
                destruct idx as [|[|[|[|?]]]]; simpl in Hbv_sync; try discriminate; try lia;
                (repeat match type of Hb_rest with _ /\ _ => destruct Hb_rest as [? Hb_rest] end;
                 cbv beta iota delta [Nat.eqb] in Hb_rest |- *; destruct Hb_rest as [Hx Hy];
                 repeat split; try assumption; try (unfold slots'; apply in_or_app; left; assumption);
                   [unfold keys'; rewrite app_nth1 by lia; exact Hx | unfold keys'; rewrite app_nth1 by lia; exact Hy])]
            |exact Hv_qs
            |exact Hdisj_bv
            |intros k q Hk; unfold keys' in Hk; destruct (Nat.lt_ge_cases k j) as [Hlt|Hge];
               [rewrite nth_error_app1 in Hk by lia; rewrite Hown_same by exact Hlt; unfold slots'; apply in_or_app; left; exact (Hslot_k k q Hk)
               |rewrite nth_error_app2 in Hk by lia; rewrite Hlen_k in Hk; destruct (k - j) as [|d] eqn:Ed; simpl in Hk; [|destruct d; discriminate]; inversion Hk; subst q; assert (k = j) by lia; subst k; unfold key_owner; rewrite Nat.ltb_irrefl; simpl; unfold slots'; apply in_or_app; right; left; reflexivity]
            |intros q o wk Hin; unfold slots' in Hin; apply in_app_or in Hin as [Hold|[Heq|[]]];
               [destruct (Hslot_inv q o wk Hold) as [[k [Hkk [Ho Hw]]]|Hr];
                  [left; exists k; assert (k < j) by (assert (k < length keys) by (apply nth_error_Some; congruence); lia);
                   split; [unfold keys'; rewrite nth_error_app1 by lia; exact Hkk | split; [rewrite Hown_same by exact H; exact Ho | exact Hw]]
                  |right; exact Hr]
               |inversion Heq; subst q o wk; left; exists j; split; [unfold keys'; rewrite nth_error_app2 by lia; rewrite Hlen_k, Nat.sub_diag; reflexivity|]; split; [unfold key_owner; rewrite Nat.ltb_irrefl; reflexivity | reflexivity]]
            |unfold slot_entry in *; unfold slots', keys'; rewrite !length_app; simpl; lia]. }
        assert (Hms_s' : multistep (qs', s') la' end_state' pi').
        { replace s' with (insert s K.Seller (subst_expression_in_process 0 0 (Val (QVal q_new)) (p_send (S_dst j) 0 (Var 0) (S_tail k0 k1 (S j)))))
            by (unfold s', proc_S; cbn [subst_expression_in_process subst_expression Nat.eqb Nat.ltb]; rewrite S_tail_subst_noop; reflexivity); exact Hms'. }
        destruct (IHq (7 - j) ltac:(unfold kd_rem_qow in Hrq; lia) la' end_state' pi' sent_ok qs' s' Hinv' Hms_s' Hfin')
          as [Hok_l [Hnab_l [Hdim' [dst' [Hbd' [Hsp' Hray']]]]]].
        split; [intro Hsf; rewrite Htx_eq by (intros ?; discriminate); exact (Hok_l Hsf)|].
        split; [intro Hc; apply Hnab_l; rewrite <- Htx_eq by (intros ?; discriminate); exact Hc|].
        destruct Hperm as [_ [Hdim_p [perm [Hfix [Hcorr Hray_p]]]]].
        pose proof (wire_perm_equiv_in_bounds (qstate_map qs) end_state' end_state Hdim_p perm Hcorr Hdim_p) as Hperm_bd.
        assert (Hperm_bd8 : forall w, w < qstate_dim qs0 + 8 -> perm w < qstate_dim qs0 + 8)
          by (intros w Hw; rewrite <- Hdim'; apply Hperm_bd; rewrite Hdim'; exact Hw).
        assert (Hdim_end : qstate_dim (fst end_state) = qstate_dim qs0 + 8) by lia.
        exists Hdim_end, (fun k => perm (dst' k)).
        split; [intros k Hk; apply Hperm_bd8; exact (Hbd' k Hk)|].
        split.
        { intros r ow idx Hr0; destruct (Hsp' r ow idx Hr0) as [Hlk' Hd'].
          assert (Hr_qs : qstate_map qs r = Some (ow, idx)) by (destruct Hok as [_ [_ [Hs0 _]]]; exact (Hs0 r ow idx Hr0)).
          destruct (Hcorr r) as [[Hnone_r _]|[ow' [i1 [i2 [H1 [H2 Hp]]]]]]; [congruence|].
          assert (ow' = ow /\ i1 = idx) by (rewrite Hlk' in H1; inversion H1; auto).
          destruct H as [-> ->]; rewrite (Hfix r ow idx Hr_qs) in Hp; subst i2.
          split; [exact H2 | rewrite Hd'; exact (Hfix r ow idx Hr_qs)]. }
        { eapply ray_equiv_trans.
          - replace (transport_state_vector Hdim_end (qstate_vec (fst end_state)))
              with (transport_state_vector Hdim' (transport_state_vector Hdim_p (qstate_vec (fst end_state))))
              by (apply wf_state_vector_of_amp; [apply WF_transport_state_vector; apply WF_transport_state_vector | apply WF_transport_state_vector | intro; rewrite !amp_transport_state_vector; reflexivity]; exact (proj1 (proj2_sig (projT2 (fst end_state))))).
            exact (ray_equiv_transport _ _ Hdim' _ _ Hray_p).
          - replace (transport_state_vector Hdim' (perm_vec perm (qstate_vec (fst end_state'))))
              with (perm_vec perm (transport_state_vector Hdim' (qstate_vec (fst end_state'))))
              by (apply wf_state_vector_of_amp; [apply perm_vec_wf | apply WF_transport_state_vector; apply perm_vec_wf | intro f; rewrite (amp_transport_state_vector _ _ Hdim'), (amp_perm_vec _ _ _ _ Hperm_bd), (amp_perm_vec _ _ _ _ Hperm_bd8), (amp_transport_state_vector _ _ Hdim'); reflexivity]).
            eapply ray_equiv_trans; [exact (perm_vec_ray_equiv _ perm _ _ Hray')|].
            rewrite perm_vec_comp; [apply ray_equiv_refl | exact Hperm_bd8 | exact Hbd']. }
      + (* Case 2: Seller is at S_send or S_done — dispatch to the 5 single-step preservation lemmas *)
        inversion Hms as [|? [qs' s'] ? r1 r2 ? ? Hstep Htail]; subst.
        assert (Hnr : forall pt P, s pt = Some P -> forall R, P <> p_rec R).
        { intros pt P Hp R.
          destruct (participant_dec pt K.Seller) as [->|H1]; [rewrite HS in Hp; inversion Hp; subst; destruct s_st; [contradiction|simpl; discriminate|simpl; discriminate]|].
          destruct (participant_dec pt K.Buyer) as [->|H2]; [rewrite HB in Hp; inversion Hp; subst; apply proc_B_nonrec|].
          destruct (participant_dec pt K.Verif) as [->|H3]; [rewrite HV in Hp; inversion Hp; subst; apply proc_V_nonrec|].
          destruct (participant_dec pt Env) as [->|H4]; [rewrite HE in Hp; inversion Hp; subst; apply proc_E_nonrec|].
          rewrite (Hnone pt H1 H2 H3 H4) in Hp; discriminate. }
        assert (Hpres := step_participants_present qs s act qs' s' r1 Hstep).
        assert (Hact : match act with
                       | Tau pt => pt = K.Seller \/ pt = K.Buyer \/ pt = K.Verif \/ pt = Env
                       | Transmit p1 p2 _ _ =>
                           (p1 = K.Seller \/ p1 = K.Buyer \/ p1 = K.Verif \/ p1 = Env) /\
                           (p2 = K.Seller \/ p2 = K.Buyer \/ p2 = K.Verif \/ p2 = Env)
                       end).
        { destruct act as [pt|p1 p2 l v]; simpl in Hpres.
          - destruct (participant_dec pt K.Seller); auto; destruct (participant_dec pt K.Buyer); auto;
            destruct (participant_dec pt K.Verif); auto; destruct (participant_dec pt Env); auto;
            exfalso; apply Hpres; exact (Hnone pt n n0 n1 n2).
          - destruct Hpres as [H1 H2]; split;
            [destruct (participant_dec p1 K.Seller); auto; destruct (participant_dec p1 K.Buyer); auto;
             destruct (participant_dec p1 K.Verif); auto; destruct (participant_dec p1 Env); auto;
             exfalso; apply H1; exact (Hnone p1 n n0 n1 n2)
            |destruct (participant_dec p2 K.Seller); auto; destruct (participant_dec p2 K.Buyer); auto;
             destruct (participant_dec p2 K.Verif); auto; destruct (participant_dec p2 Env); auto;
             exfalso; apply H2; exact (Hnone p2 n n0 n1 n2)]. }
        destruct act as [pt|p1 p2 l v].
        * destruct Hact as [->|[->|[->| ->]]].
          -- destruct s_st; [contradiction | simpl in HS; kd_bad_tau | simpl in HS; kd_bad_tau].
          -- destruct (IH end_state r2 sent_ok qs' s' (kd_step_tau_buyer qs0 k0 k1 sent_ok _ qs s qs' s' r1 Hnr Hinv_full Hstep) Htail Hfin) as [H1 [H2 H3]].
             split; [intro Hsf; right; exact (H1 Hsf) | split; [intros [Hbad|Htl]; [discriminate|exact (H2 Htl)] | exact H3]].
          -- destruct (IH end_state r2 sent_ok qs' s' (kd_step_tau_verif qs0 k0 k1 sent_ok _ qs s qs' s' r1 Hnr Hinv_full Hstep) Htail Hfin) as [H1 [H2 H3]].
             split; [intro Hsf; right; exact (H1 Hsf) | split; [intros [Hbad|Htl]; [discriminate|exact (H2 Htl)] | exact H3]].
          -- destruct e_st; simpl in HE; kd_bad_tau.
        * pose proof (step_tx_neq _ _ _ _ _ _ _ Hstep) as Hneq_tx.
          destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]];
            try (exfalso; exact (Hneq_tx eq_refl));
            try solve [destruct e_st; simpl in HE; kd_bad_tx Hnr];
            try solve [destruct s_st; [contradiction | simpl in HS; unfold S_dst in HS; destruct (j <? 4); kd_bad_tx Hnr | simpl in HS; kd_bad_tx Hnr]].
          -- destruct (kd_step_tx_seller s_st qs0 k0 k1 sent_ok _ qs s qs' s' r1 K.Buyer l v la end_state r2 Hnr Hnot_qow Hinv_at Hstep Htail Hfin)
               as [[Hnok Hnab] [s_post [Hinv' Hms_post]]].
             destruct (IH end_state r2 sent_ok qs' s_post Hinv' Hms_post Hfin) as [H1 [H2 H3]].
             split; [intro Hsf; right; exact (H1 Hsf) | split; [intros [Hbad|Htl]; [exact (Hnab Hbad)|exact (H2 Htl)] | exact H3]].
          -- destruct (kd_step_tx_seller s_st qs0 k0 k1 sent_ok _ qs s qs' s' r1 K.Verif l v la end_state r2 Hnr Hnot_qow Hinv_at Hstep Htail Hfin)
               as [[Hnok Hnab] [s_post [Hinv' Hms_post]]].
             destruct (IH end_state r2 sent_ok qs' s_post Hinv' Hms_post Hfin) as [H1 [H2 H3]].
             split; [intro Hsf; right; exact (H1 Hsf) | split; [intros [Hbad|Htl]; [exact (Hnab Hbad)|exact (H2 Htl)] | exact H3]].
          -- destruct (IH end_state r2 sent_ok qs' s' (kd_step_tx_bv qs0 k0 k1 sent_ok _ qs s qs' s' r1 K.Buyer K.Verif l v Hnr (or_introl (conj eq_refl eq_refl)) Hinv_full Hstep) Htail Hfin) as [H1 [H2 H3]].
             split; [intro Hsf; right; exact (H1 Hsf) | split; [intros [Hbad|Htl]; [inversion Hbad|exact (H2 Htl)] | exact H3]].
          -- destruct (IH end_state r2 sent_ok qs' s' (kd_step_tx_bv qs0 k0 k1 sent_ok _ qs s qs' s' r1 K.Verif K.Buyer l v Hnr (or_intror (conj eq_refl eq_refl)) Hinv_full Hstep) Htail Hfin) as [H1 [H2 H3]].
             split; [intro Hsf; right; exact (H1 Hsf) | split; [intros [Hbad|Htl]; [inversion Hbad|exact (H2 Htl)] | exact H3]].
          -- destruct (kd_step_tx_verif_env qs0 k0 k1 sent_ok _ qs s qs' s' r1 l v Hnr Hinv_full Hstep) as [-> [-> Hinv']].
             destruct (IH end_state r2 true qs' s' Hinv' Htail Hfin) as [_ [H2 H3]].
             split; [intro; left; reflexivity | split; [intros [Hbad|Htl]; [inversion Hbad|exact (H2 Htl)] | exact H3]].
  Qed.

  Theorem KeyDistribution_correct : S.KeyDistribution_correct_spec.
  Proof.
    intros qs0 end_state k0 k1 actions pi Hms Hfin.
    assert (Hinv0 : kd_inv qs0 k0 k1 false 8 qs0 (KD.key_distribution k0 k1)).
    { exists (S_qow 0), (B_recv 0), (V_recv 0), E_wait, nil, nil, nil, nil, None, None.
      apply kd_split_inv.
      - unfold KD.key_distribution; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity.
      - unfold KD.key_distribution; repeat rewrite insert_neq by discriminate; rewrite insert_eq; cbn [proc_B B_recv_tail]; rewrite subst_env_proc_nil; reflexivity.
      - unfold KD.key_distribution; repeat rewrite insert_neq by discriminate; rewrite insert_eq; cbn [proc_V V_recv_tail]; rewrite subst_env_proc_nil; reflexivity.
      - unfold KD.key_distribution; rewrite insert_eq; reflexivity.
      - intros pt H1 H2 H3 H4; unfold KD.key_distribution; repeat rewrite insert_neq by congruence; reflexivity.
      - reflexivity.
      - unfold kd_slots_ok; cbv zeta; simpl;
          split; [lia | split; [exact (NoDup_nil _) | split; [auto | split; [intros [|?] ? ? ? Hnth; discriminate | auto]]]].
      - unfold kd_qamp; cbv zeta; exists Complex.C1, (eq_sym (Nat.add_0_r _)); split; [exact C1_neq_C0|intro g; rewrite amp_transport_state_vector; simpl; lca].
      - exact (NoDup_nil _).
      - split; [lia|reflexivity].
      - reflexivity.
      - reflexivity.
      - split; [lia|lia].
      - split; [lia|right; split; [reflexivity|lia]].
      - exact Logic.I.
      - exact Logic.I.
      - split; [discriminate|reflexivity].
      - reflexivity.
      - reflexivity.
      - exact Logic.I.
      - intros [|?] ? Hnth; discriminate.
      - intros ? ? ? [].
      - reflexivity. }
    destruct (kd_inv_step qs0 k0 k1 8 actions end_state pi false qs0 (KD.key_distribution k0 k1) Hinv0 Hms Hfin)
      as [H1 [H2 [Hdim [dst_of [_ [Hsp Hray]]]]]].
    split; [exact (H1 eq_refl) | split; [exact H2 | exists Hdim, dst_of; exact (conj Hsp Hray)]].
  Qed.

End KeyDistributionCorrectness.
