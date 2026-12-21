(** * Reusable Operational, Permutation, Gate, and Substitution Helpers
    ==================================================================

    Fast-compiling companion to [BasisSemantics] providing:
      1. Ownership-map surjectivity and wire-permutation composition helpers.
      2. Non-recursive [unfoldM]/[equivalent] lookup and [step] wrappers
         yielding direct [amp] equations for every QuEST action.
      3. Derived Clifford+T single-qubit sequence lemmas ([X], [Z], [I],
         [Sdag], [Tdag]).
      4. Closed-value de Bruijn environment substitution helpers.
*)

From SQIR Require Import SQIR UnitaryOps.
Require Import Reals Nat Bool List Lia.
Require Import Coq.Logic.Classical_Prop.
Require Import Coq.Program.Equality.
Require Import Automation FMap header Primitives Process.
Require Import FunctionalCorrectnessHelpers StateSpecHelpers CorrectnessSpecs.
Require Export BasisSemantics.

Local Open Scope nat_scope.


(** ** 1. Ownership-Map Surjectivity and Wire-Permutation Helpers *)

Lemma NoDup_incl_nat_range : forall (l : list nat) (M : nat),
  NoDup l ->
  Forall (fun n => n < M) l ->
  length l = M ->
  forall k, k < M -> In k l.
Proof.
  intros l M Hnd Hbd Hlen k Hk.
  apply NNPP; intro Hnot.
  assert (Hnd_ext : NoDup (k :: l)) by (constructor; assumption).
  assert (Hincl : incl (k :: l) (seq 0 M)).
  { intros x Hin. apply in_seq; split; [lia|].
    destruct Hin as [->|Hin]; [lia|].
    rewrite Forall_forall in Hbd; exact (Hbd x Hin). }
  pose proof (NoDup_incl_length Hnd_ext Hincl) as Hle.
  simpl in Hle; rewrite length_seq in Hle; lia.
Qed.

Lemma quantum_map_surjective : forall qm,
  quantum_map_wf qm ->
  forall idx, idx < length (elems qubit_reference (participant * nat) qm) ->
  exists r owner, qm r = Some (owner, idx).
Proof.
  intros qm [Hnd Hbd] idx Hidx.
  pose proof (NoDup_incl_nat_range
    (map (fun qpn => snd (snd qpn)) (elems _ _ qm))
    (length (elems _ _ qm)) Hnd Hbd (length_map _ _) idx Hidx) as Hin.
  apply in_map_iff in Hin as [[r [owner idx']] [Heq Hin]].
  simpl in Heq; subst idx'.
  exists r, owner.
  apply (proj1 (proj2 (specs _ _ qm) r (owner, idx))); exact Hin.
Qed.

Lemma quantum_map_lookup_lt : forall qs r owner idx,
  qstate_map qs r = Some (owner, idx) -> idx < qstate_dim qs.
Proof.
  intros qs r owner idx Hlookup.
  exact (quantum_map_lookup_index_lt (qstate_map qs) (proj2_sig (projT1 qs)) r owner idx Hlookup).
Qed.

Lemma quantum_map_eq_of_pointwise : forall (qm1 qm2 : finite_map qubit_reference (participant * nat)),
  (forall r, qm1 r = qm2 r) -> equivalent qm1 qm2.
Proof.
  intros qm1 qm2 Hpt.
  split; unfold included; intros r v Hr; [rewrite <- Hpt|rewrite Hpt]; exact Hr.
Qed.

Lemma wire_perm_equiv_in_bounds : forall (base_qm : finite_map qubit_reference (participant * nat)) (s1 s2 : state) (Hdim : qstate_dim (fst s2) = qstate_dim (fst s1)) (perm : nat -> nat),
  (forall r,
     (qstate_map (fst s1) r = None /\ qstate_map (fst s2) r = None) \/
     (exists owner i1 i2,
        qstate_map (fst s1) r = Some (owner, i1) /\
        qstate_map (fst s2) r = Some (owner, i2) /\
        perm i1 = i2)) ->
  qstate_dim (fst s2) = qstate_dim (fst s1) ->
  forall j, j < qstate_dim (fst s1) -> perm j < qstate_dim (fst s1).
Proof.
  intros base_qm s1 s2 Hdim perm Hcorr Hdeq j Hj.
  destruct (quantum_map_surjective (qstate_map (fst s1)) (proj2_sig (projT1 (fst s1))) j Hj)
    as [r [owner Hr]].
  destruct (Hcorr r) as [[Hnone _]|[owner' [i1 [i2 [H1 [H2 Hp]]]]]].
  - congruence.
  - assert (i1 = j) by congruence; subst i1.
    rewrite Hp.
    rewrite <- Hdeq.
    exact (quantum_map_lookup_lt (fst s2) r owner' i2 H2).
Qed.

Lemma ray_equiv_transport : forall n m (H : n = m) v w,
  @ray_equiv (2 ^ n) 1 v w ->
  @ray_equiv (2 ^ m) 1 (transport_state_vector H v) (transport_state_vector H w).
Proof. intros n m H v w Hray; destruct H; exact Hray. Qed.

Lemma state_vector_1_nonzero : forall (psi : state_vector 1),
  state_vector_wf psi ->
  exists b : bool, psi (b2n b) 0%nat <> Complex.C0.
Proof.
  intros psi [Hwf [_ Hproj]].
  destruct (Hproj 0 ltac:(lia)) as [b [Hnz _]].
  apply (proj1 (proj_norm_nonzero_iff 1 0 b psi ltac:(lia) Hwf)) in Hnz as [f [Hf0 Hne]].
  exists b.
  unfold amp, bits_to_nat in Hne; simpl in Hne.
  rewrite Hf0 in Hne.
  destruct b; exact Hne.
Qed.

Lemma amp_append_qubits_vec_4_4 : forall N (v : state_vector N) (p0 p1 : state_vector 1) f,
  amp (N + 8)
    (append_qubits_vec v (p0 :: p0 :: p0 :: p0 :: p1 :: p1 :: p1 :: p1 :: nil)) f =
    (amp N v f *
     p0 (b2n (f N)) 0%nat *
     p0 (b2n (f (N + 1)%nat)) 0%nat *
     p0 (b2n (f (N + 2)%nat)) 0%nat *
     p0 (b2n (f (N + 3)%nat)) 0%nat *
     p1 (b2n (f (N + 4)%nat)) 0%nat *
     p1 (b2n (f (N + 5)%nat)) 0%nat *
     p1 (b2n (f (N + 6)%nat)) 0%nat *
     p1 (b2n (f (N + 7)%nat)) 0%nat)%C.
Proof.
  intros N v p0 p1 f.
  cbn [append_qubits_vec].
  rewrite !amp_transport_state_vector.
  rewrite !amp_kron_right_vec.
  replace (S (S (S (S (S (S (S N))))))) with (N + 7) by lia.
  replace (S (S (S (S (S (S N)))))) with (N + 6) by lia.
  replace (S (S (S (S (S N))))) with (N + 5) by lia.
  replace (S (S (S (S N)))) with (N + 4) by lia.
  replace (S (S (S N))) with (N + 3) by lia.
  replace (S (S N)) with (N + 2) by lia.
  replace (S N) with (N + 1) by lia.
  lca.
Qed.

Lemma ray_equiv_trans_transport : forall n m (H : n = m) u v w,
  @ray_equiv (2 ^ m) 1 u (transport_state_vector H v) ->
  @ray_equiv (2 ^ n) 1 v w ->
  @ray_equiv (2 ^ m) 1 u (transport_state_vector H w).
Proof.
  intros n m H u v w H1 H2.
  eapply ray_equiv_trans; [exact H1|apply ray_equiv_transport; exact H2].
Qed.


(** ** 2. Non-Recursive [unfoldM] / [equivalent] and [step] Wrappers *)

Lemma unfoldM_nonrec_eq : forall M M',
  unfoldM M M' ->
  (forall pt P, M pt = Some P -> forall R, P <> p_rec R) ->
  forall pt, M' pt = M pt.
Proof.
  intros M M' Hunf Hnr pt.
  destruct (M pt) as [P|] eqn:Hp.
  - exact (unfoldM_lookup_nonrec M M' pt P Hunf Hp (Hnr pt P Hp)).
  - destruct (Hunf pt) as [[_ Hnone]|[P0 [? [H0 _]]]]; congruence.
Qed.

Lemma equivalent_lookup : forall (M M' : session) pt,
  equivalent M M' -> M' pt = M pt.
Proof.
  intros M M' pt [H1 H2].
  destruct (M pt) as [P|] eqn:Hp.
  - exact (H1 pt P Hp).
  - destruct (M' pt) as [P'|] eqn:Hp'; [|reflexivity].
    pose proof (H2 pt P' Hp') as Hc; congruence.
Qed.

Lemma unfoldM_insert_nonrec_eq : forall M M' p P,
  unfoldM (insert M p P) M' ->
  (forall pt Q, M pt = Some Q -> forall R, Q <> p_rec R) ->
  (forall R, P <> p_rec R) ->
  forall pt, M' pt = insert M p P pt.
Proof.
  intros M M' p P Hunf HnrM HnrP.
  apply unfoldM_nonrec_eq; [exact Hunf|].
  intros pt Q Hq.
  destruct (participant_dec pt p) as [->|Hne].
  - rewrite insert_eq in Hq; inversion Hq; subst; exact HnrP.
  - rewrite insert_neq in Hq by congruence; exact (HnrM pt Q Hq).
Qed.

Lemma step_newq_amp : forall qs (s : session) p P qs' s' r,
  s p = Some (p_newq P) ->
  step (qs, s) (Tau p) (qs', s') r ->
  exists q (Hfresh : ~ In q (map fst (elems qubit_reference (participant * nat) (qstate_map qs))))
         (Hdim : qstate_dim qs' = S (qstate_dim qs)),
    qstate_map qs' q = Some (p, qstate_dim qs) /\
    (forall r', r' <> q -> qstate_map qs' r' = qstate_map qs r') /\
    (forall f, amp (S (qstate_dim qs)) (transport_state_vector Hdim (qstate_vec qs')) f =
       if f (qstate_dim qs) then Complex.C0 else amp (qstate_dim qs) (qstate_vec qs) f) /\
    unfoldM (insert s p (subst_expression_in_process 0 0 (Val (QVal q)) P)) s' /\
    r = 1%R.
Proof.
  intros qs s p P qs' s' r Hp Hstep.
  destruct (step_inv_New qs s p P qs' s' r Hp Hstep) as [q [Hfresh [Hqs' [Hunf Hr]]]].
  subst qs' r.
  exists q, Hfresh, (add_new_qubit_dim qs p q Hfresh).
  repeat split.
  - apply add_new_qubit_map_eq.
  - intros r' Hne; apply add_new_qubit_map_neq; exact Hne.
  - intro f; apply add_new_qubit_amp.
  - exact Hunf.
Qed.

Lemma step_unitary_1_amp : forall qs (s : session) p (U : quantum_gate 1) q P qs' s' r owner idx,
  s p = Some (p_unitary 1 U (Val (QVal q) :: nil) P) ->
  qstate_map qs q = Some (owner, idx) ->
  step (qs, s) (Tau p) (qs', s') r ->
  exists (Hdim : qstate_dim qs' = qstate_dim qs),
    owner = p /\
    qstate_map qs' = qstate_map qs /\
    (forall g, amp (qstate_dim qs) (transport_state_vector Hdim (qstate_vec qs')) g =
       amp (qstate_dim qs)
         (uc_eval (match U with
                   | UH => @SQIR.H (qstate_dim qs) idx
                   | US => @SQIR.P (qstate_dim qs) idx
                   | UT => @SQIR.T (qstate_dim qs) idx
                   | UCNOT => @SQIR.H (qstate_dim qs) idx
                   end) × qstate_vec qs) g) /\
    unfoldM (insert s p P) s' /\ r = 1%R.
Proof.
  intros qs s p U q P qs' s' r owner idx Hp Hlookup Hstep.
  destruct (step_inv_Unitary qs s p 1 U (Val (QVal q) :: nil) P qs' s' r Hp Hstep)
    as [lq [Hlen [Hdim [Hle [Happ [Hnd [Hown [Hunf Hr]]]]]]]].
  destruct lq as [|q' [|? ?]]; simpl in Hle; try discriminate.
  inversion Hle; subst q'.
  inversion Hown as [|? ? [idx' Hlk'] _]; subst.
  change (qstate_map qs q = Some (p, idx')) in Hlk'.
  assert (Hown_eq : owner = p /\ idx = idx') by (rewrite Hlookup in Hlk'; inversion Hlk'; auto).
  destruct Hown_eq as [Howner Hidx]; subst owner idx'.
  destruct (apply_unitary_1_inv qs U q qs' idx p Hlen Hdim Happ Hlookup) as [Hdeq [Hmap Hamp]].
  exists Hdeq; repeat split; try assumption.
Qed.

Lemma step_unitary_2_amp : forall qs (s : session) p (U : quantum_gate 2) q1 q2 P qs' s' r p1 i1 p2 i2,
  s p = Some (p_unitary 2 U (Val (QVal q1) :: Val (QVal q2) :: nil) P) ->
  qstate_map qs q1 = Some (p1, i1) ->
  qstate_map qs q2 = Some (p2, i2) ->
  step (qs, s) (Tau p) (qs', s') r ->
  exists (Hdim : qstate_dim qs' = qstate_dim qs),
    p1 = p /\ p2 = p /\ i1 <> i2 /\ q1 <> q2 /\
    qstate_map qs' = qstate_map qs /\
    (forall g, amp (qstate_dim qs) (transport_state_vector Hdim (qstate_vec qs')) g =
       amp (qstate_dim qs) (uc_eval (@SQIR.CNOT (qstate_dim qs) i1 i2) × qstate_vec qs) g) /\
    unfoldM (insert s p P) s' /\ r = 1%R.
Proof.
  intros qs s p U q1 q2 P qs' s' r p1 i1 p2 i2 Hp H1 H2 Hstep.
  destruct (step_inv_Unitary qs s p 2 U (Val (QVal q1) :: Val (QVal q2) :: nil) P qs' s' r Hp Hstep)
    as [lq [Hlen [Hdim [Hle [Happ [Hnd [Hown [Hunf Hr]]]]]]]].
  destruct lq as [|q1' [|q2' [|? ?]]]; simpl in Hle; try discriminate.
  inversion Hle; subst q1' q2'.
  inversion Hown as [|? ? [i1' Hlk1] Hown2]; subst.
  inversion Hown2 as [|? ? [i2' Hlk2] _]; subst.
  change (qstate_map qs q1 = Some (p, i1')) in Hlk1.
  change (qstate_map qs q2 = Some (p, i2')) in Hlk2.
  rewrite H1 in Hlk1; inversion Hlk1; subst p1 i1'.
  rewrite H2 in Hlk2; inversion Hlk2; subst p2 i2'.
  inversion Hnd as [|? ? Hnni _]; subst.
  assert (Hqneq : q1 <> q2) by (intro Heq; apply Hnni; left; symmetry; exact Heq).
  assert (Hineq : i1 <> i2) by (intro Heq; subst i2; apply Hqneq; exact (quantum_map_lookup_unique _ (proj2_sig (projT1 qs)) q1 q2 p p i1 H1 H2)).
  destruct (apply_unitary_2_inv qs U q1 q2 qs' i1 i2 p p Hlen Hdim Happ H1 H2) as [Hdeq [Hmap Hamp]].
  exists Hdeq; repeat split; try assumption.
Qed.

Lemma step_meas_amp : forall qs (s : session) p q P qs' s' r owner idx,
  s p = Some (p_measure (Val (QVal q)) P) ->
  qstate_map qs q = Some (owner, idx) ->
  step (qs, s) (Tau p) (qs', s') r ->
  exists (b : bool) (rem : nat) (Hdim : qstate_dim qs = S rem) (Hdim' : qstate_dim qs' = rem)
         (c : Complex.C),
    owner = p /\
    c <> Complex.C0 /\
    (idx <= rem)%nat /\
    (exists f, f idx = b /\ amp (S rem) (transport_state_vector Hdim (qstate_vec qs)) f <> Complex.C0) /\
    qstate_map qs' = remove_and_reindex_qubit_map (qstate_map qs) q idx /\
    (forall g, amp rem (transport_state_vector Hdim' (qstate_vec qs')) g =
       (c * amp (S rem) (transport_state_vector Hdim (qstate_vec qs)) (ins_bit idx b g))%C) /\
    unfoldM (insert s p (subst_expression_in_process 0 0 (Val (Primitives.Bool b)) P)) s'.
Proof.
  intros qs s p q P qs' s' r owner idx Hp Hlookup Hstep.
  destruct (step_inv_Meas qs s p (Val (QVal q)) P qs' s' r Hp Hstep)
    as [q' [idx' [b [Hprob [Hlk' [Hlen [Hnz [Heq [Hmeas Hunf]]]]]]]]].
  inversion Heq; subst q'.
  pose proof Hlk' as Hlk0; change (qstate_map qs q = Some (p, idx')) in Hlk0.
  rewrite Hlookup in Hlk0; inversion Hlk0; subst owner idx'.
  destruct (measure_qubit_nonzero_amp qs qs' Hprob q p idx b _ Hlen Hnz Hmeas)
    as [rem [Hdim [Hdim' [c [Hc [Hmap [Hle Hamp]]]]]]].
  assert (Hidx_lt : (idx < S rem)%nat) by lia.
  assert (Hnz' : norm (proj idx (S rem) b × transport_state_vector Hdim (qstate_vec qs)) <> 0%R).
  { intro Hz; apply Hnz.
    change (norm (proj idx (qstate_dim qs) b × qstate_vec qs) = 0%R).
    rewrite <- (@transport_state_vector_norm (qstate_dim qs) (S rem) Hdim (proj idx (qstate_dim qs) b × qstate_vec qs)).
    rewrite (@transport_state_vector_proj (qstate_dim qs) (S rem) Hdim idx b (qstate_vec qs)).
    exact Hz. }
  pose proof (proj1 (proj_norm_nonzero_iff (S rem) idx b
    (transport_state_vector Hdim (qstate_vec qs)) Hidx_lt
    (WF_transport_state_vector _ _ Hdim (qstate_vec qs) (proj1 (proj2_sig (projT2 qs))))) Hnz')
    as Hwit.
  exists b, rem, Hdim, Hdim', c.
  repeat split; try assumption.
Qed.

Lemma step_comm_Q_amp : forall qs (s : session) p q l l_send v qs' s' r e P lQ,
  s p = Some (p_send q l_send e P) ->
  s q = Some (p_recv p lQ) ->
  step (qs, s) (Transmit p q l (QVal v)) (qs', s') r ->
  exists Q old idx (Hdim : qstate_dim qs' = qstate_dim qs),
    l = l_send /\
    p <> q /\
    qstate_map qs v = Some (old, idx) /\
    header.onth l_send lQ = Some Q /\
    evaluate_expression e = Some (QVal v) /\
    qstate_map qs' v = Some (q, idx) /\
    (forall r', r' <> v -> qstate_map qs' r' = qstate_map qs r') /\
    (forall f, amp (qstate_dim qs) (transport_state_vector Hdim (qstate_vec qs')) f =
       amp (qstate_dim qs) (qstate_vec qs) f) /\
    unfoldM (insert (insert s q (subst_expression_in_process 0 0 (Val (QVal v)) Q)) p P) s' /\
    r = 1%R.
Proof.
  intros qs s p q l l_send v qs' s' r e P lQ Hp Hq Hstep.
  destruct (step_tx_from_nonrec qs s p q l (QVal v) qs' s' r _ _ Hstep Hp Hq
    ltac:(intros ? Heq; discriminate) ltac:(intros ? Heq; discriminate))
    as [e' [P' [lQ' [HeqP _]]]].
  inversion HeqP; subst l_send e' P'.
  destruct (step_inv_Comm_Q qs s p q l v qs' s' r e P lQ Hstep Hp Hq)
    as [Q [old [idx [Hlk [Hneq [Hnth [Heval [Hqs' [Hunf Hr]]]]]]]]].
  subst qs' r.
  exists Q, old, idx, (transfer_qubit_dim _ _ _ _ q v old idx Hlk).
  repeat split; try assumption.
  - apply transfer_qubit_map_eq.
  - intros r' Hne; apply transfer_qubit_map_neq; exact Hne.
  - intro f; apply transfer_qubit_amp.
Qed.

Lemma step_comm_C_amp : forall qs (s : session) p q l l_send v qs' s' r e P lQ,
  (forall q0, v <> QVal q0) ->
  s p = Some (p_send q l_send e P) ->
  s q = Some (p_recv p lQ) ->
  step (qs, s) (Transmit p q l v) (qs', s') r ->
  exists Q,
    l = l_send /\
    p <> q /\
    header.onth l_send lQ = Some Q /\
    evaluate_expression e = Some v /\
    unfoldM (insert (insert s q (subst_expression_in_process 0 0 (Val v) Q)) p P) s' /\
    qs' = qs /\ r = 1%R.
Proof.
  intros qs s p q l l_send v qs' s' r e P lQ Hnotq Hp Hq Hstep.
  destruct (step_tx_from_nonrec qs s p q l v qs' s' r _ _ Hstep Hp Hq
    ltac:(intros ? Heq; discriminate) ltac:(intros ? Heq; discriminate))
    as [e' [P' [lQ' [HeqP _]]]].
  inversion HeqP; subst l_send e' P'.
  destruct (step_inv_Comm_C qs s p q l v qs' s' r e P lQ Hnotq Hstep Hp Hq)
    as [Q [Hneq [Hnth [Heval [Hunf [Hqs' Hr]]]]]].
  exists Q; repeat split; try assumption.
Qed.

Lemma step_comm_Q_val : forall qs (s : session) p q l l_send v q_sent qs' s' r P lQ,
  s p = Some (p_send q l_send (Val (QVal q_sent)) P) ->
  s q = Some (p_recv p lQ) ->
  step (qs, s) (Transmit p q l v) (qs', s') r ->
  exists Q old idx (Hdim : qstate_dim qs' = qstate_dim qs),
    l = l_send /\
    v = QVal q_sent /\
    p <> q /\
    qstate_map qs q_sent = Some (old, idx) /\
    header.onth l_send lQ = Some Q /\
    qstate_map qs' q_sent = Some (q, idx) /\
    (forall r', r' <> q_sent -> qstate_map qs' r' = qstate_map qs r') /\
    (forall f, amp (qstate_dim qs) (transport_state_vector Hdim (qstate_vec qs')) f =
       amp (qstate_dim qs) (qstate_vec qs) f) /\
    unfoldM (insert (insert s q (subst_expression_in_process 0 0 (Val (QVal q_sent)) Q)) p P) s' /\
    r = 1%R.
Proof.
  intros qs s p q l l_send v q_sent qs' s' r P lQ Hp Hq Hstep.
  destruct (step_tx_from_nonrec qs s p q l v qs' s' r _ _ Hstep Hp Hq
    ltac:(intros ? Heq; discriminate) ltac:(intros ? Heq; discriminate))
    as [e' [P' [lQ' [HeqP _]]]].
  inversion HeqP; subst l_send e' P'.
  destruct (step_inv_Comm s p q l v qs qs' s' r (Val (QVal q_sent)) P lQ Hstep Hp Hq)
    as [[Hnotq [? [_ [_ [Heval _]]]]]|
        [v' [Q [old [idx [Hlk [Hv [Hneq [Hnth [Heval [Hqs' [Hunf Hr]]]]]]]]]]]].
  - simpl in Heval; inversion Heval; exfalso; exact (Hnotq q_sent (eq_sym H0)).
  - simpl in Heval; inversion Heval; subst v' v qs' r.
    exists Q, old, idx, (transfer_qubit_dim _ _ _ _ q q_sent old idx Hlk).
    repeat split; try assumption.
    + apply transfer_qubit_map_eq.
    + intros r' Hne; apply transfer_qubit_map_neq; exact Hne.
    + intro f; apply transfer_qubit_amp.
Qed.

Lemma step_comm_C_val : forall qs (s : session) p q l l_send v v_sent qs' s' r P lQ,
  (forall q0, v_sent <> QVal q0) ->
  s p = Some (p_send q l_send (Val v_sent) P) ->
  s q = Some (p_recv p lQ) ->
  step (qs, s) (Transmit p q l v) (qs', s') r ->
  exists Q,
    l = l_send /\
    v = v_sent /\
    p <> q /\
    header.onth l_send lQ = Some Q /\
    unfoldM (insert (insert s q (subst_expression_in_process 0 0 (Val v_sent) Q)) p P) s' /\
    qs' = qs /\ r = 1%R.
Proof.
  intros qs s p q l l_send v v_sent qs' s' r P lQ Hnotq Hp Hq Hstep.
  destruct (step_tx_from_nonrec qs s p q l v qs' s' r _ _ Hstep Hp Hq
    ltac:(intros ? Heq; discriminate) ltac:(intros ? Heq; discriminate))
    as [e' [P' [lQ' [HeqP _]]]].
  inversion HeqP; subst l_send e' P'.
  destruct (step_inv_Comm s p q l v qs qs' s' r (Val v_sent) P lQ Hstep Hp Hq)
    as [[_ [Q [Hneq [Hnth [Heval [Hunf [Hqs' Hr]]]]]]]|
        [v' [_ [_ [_ [_ [_ [_ [_ [Heval _]]]]]]]]]].
  - simpl in Heval; inversion Heval; subst v.
    exists Q; repeat split; try assumption.
  - simpl in Heval; inversion Heval; exfalso; exact (Hnotq v' H0).
Qed.


(** ** 3. Derived Single-Qubit Gate Sequences on [amp] *)

Inductive u1_op := OpH | OpS | OpT.

Fixpoint run_u1 (ops : list u1_op) (qr : qubit_reference) (cont : process) : process :=
  match ops with
  | nil => cont
  | OpH :: tl => p_unitary 1 UH (Val (QVal qr) :: nil) (run_u1 tl qr cont)
  | OpS :: tl => p_unitary 1 US (Val (QVal qr) :: nil) (run_u1 tl qr cont)
  | OpT :: tl => p_unitary 1 UT (Val (QVal qr) :: nil) (run_u1 tl qr cont)
  end.

Definition apply_u1_fn (op : u1_op) (f : bool -> Complex.C) : bool -> Complex.C :=
  match op with
  | OpH => fun b => (inv_sqrt2 * (f false + (if b then -Complex.C1 else Complex.C1) * f true))%C
  | OpS => fun b => ((if b then Ci else Complex.C1) * f b)%C
  | OpT => fun b => ((if b then Cexp (PI / 4)%R else Complex.C1) * f b)%C
  end.

Fixpoint eval_u1_fn (ops : list u1_op) (f : bool -> Complex.C) : bool -> Complex.C :=
  match ops with
  | nil => f
  | op :: tl => eval_u1_fn tl (apply_u1_fn op f)
  end.

Lemma eval_u1_X : forall f b,
  eval_u1_fn (OpH :: OpS :: OpS :: OpH :: nil) f b = f (negb b).
Proof.
  intros f b; simpl.
  destruct b; simpl.
  - transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * f false)%C;
      [lca | rewrite inv_sqrt2_sq; lca].
  - transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * f true)%C;
      [lca | rewrite inv_sqrt2_sq; lca].
Qed.

Lemma eval_u1_Z : forall f b,
  eval_u1_fn (OpS :: OpS :: nil) f b = ((if b then -Complex.C1 else Complex.C1) * f b)%C.
Proof. intros f b; destruct b; simpl; lca. Qed.

Lemma eval_u1_I : forall f b,
  eval_u1_fn (OpH :: OpH :: nil) f b = f b.
Proof.
  intros f b; simpl.
  destruct b; simpl.
  - transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * f true)%C;
      [lca | rewrite inv_sqrt2_sq; lca].
  - transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * f false)%C;
      [lca | rewrite inv_sqrt2_sq; lca].
Qed.

Lemma eval_u1_Sdag : forall f b,
  eval_u1_fn (OpS :: OpS :: OpS :: nil) f b = ((if b then -Ci else Complex.C1) * f b)%C.
Proof. intros f b; destruct b; simpl; lca. Qed.

Lemma eval_u1_Tdag : forall f b,
  eval_u1_fn (OpT :: OpS :: OpS :: OpS :: nil) f b =
    ((if b then -Ci * Cexp (PI / 4)%R else Complex.C1) * f b)%C.
Proof. intros f b; destruct b; simpl; lca. Qed.

Lemma amp_u1_op_factor : forall M (v : state_vector M) w op (F : bool -> Complex.C) (rest : (nat -> bool) -> Complex.C),
  w < M ->
  (forall g b, rest (upd_bit g w b) = rest g) ->
  (forall g, amp M v g = (F (g w) * rest g)%C) ->
  forall g,
    amp M (uc_eval (match op with
                    | OpH => @SQIR.H M w
                    | OpS => @SQIR.P M w
                    | OpT => @SQIR.T M w
                    end) × v) g =
      (apply_u1_fn op F (g w) * rest g)%C.
Proof.
  intros M v w op F rest Hw Hrest Hv g.
  destruct op; simpl.
  - rewrite amp_UH by exact Hw.
    rewrite !Hv, !upd_bit_eq, !Hrest. lca.
  - rewrite amp_US by exact Hw.
    rewrite Hv. lca.
  - rewrite amp_UT by exact Hw.
    rewrite Hv. lca.
Qed.


(** ** 4. Closed-Value De Bruijn Environment Substitution Helpers *)

Fixpoint subst_env (env : list value) (depth : nat) (e : expression) : expression :=
  match e with
  | Val v => Val v
  | Var m =>
      if m <? depth then Var m
      else match nth_error env (m - depth) with
           | Some v => Val v
           | None => Var (m - length env)
           end
  | Op op args => Op op (map (subst_env env depth) args)
  end.

Fixpoint subst_env_proc (env : list value) (depth : nat) (P : process) : process :=
  match P with
  | p_var k lz => p_var k (map (subst_env env depth) lz)
  | p_end lz => p_end (map (subst_env env depth) lz)
  | p_send pt l e Q' => p_send pt l (subst_env env depth e) (subst_env_proc env depth Q')
  | p_recv pt xs => p_recv pt (smap (subst_env_proc env (S depth)) xs)
  | p_ite e Q1 Q2 => p_ite (subst_env env depth e) (subst_env_proc env depth Q1) (subst_env_proc env depth Q2)
  | p_rec Q' => p_rec (subst_env_proc env depth Q')
  | p_newq P' => p_newq (subst_env_proc env (S depth) P')
  | p_unitary n' U lz P' => p_unitary n' U (map (subst_env env depth) lz) (subst_env_proc env depth P')
  | p_measure z P' => p_measure (subst_env env depth z) (subst_env_proc env (S depth) P')
  end.

Lemma subst_env_nil : forall depth e, subst_env nil depth e = e.
Proof.
  intros depth e; induction e as [v|m|op args IH] using expression_deep_ind; simpl; auto.
  - destruct (m <? depth); [reflexivity|].
    destruct (m - depth); simpl; rewrite Nat.sub_0_r; reflexivity.
  - f_equal; clear op.
    induction args as [|a tl IHl]; simpl; [reflexivity|].
    inversion IH as [|? ? Ha Htl]; subst.
    f_equal; [exact Ha|exact (IHl Htl)].
Qed.

Lemma subst_env_proc_nil : forall depth P, subst_env_proc nil depth P = P.
Proof.
  intros depth P; revert depth.
  induction P using process_deep_ind; intros depth; simpl; f_equal;
    try apply subst_env_nil; try apply IHP; try apply IHP1; try apply IHP2;
    try (erewrite map_ext; [apply map_id|intro e; apply subst_env_nil]);
    try (induction H; simpl; repeat f_equal; auto).
Qed.

Lemma subst_expr_val_comm : forall env v depth e,
  subst_expression depth depth (Val v) (subst_env env (S depth) e) =
    subst_env (v :: env) depth e.
Proof.
  intros env v depth e.
  induction e as [v0|m|op args IH] using expression_deep_ind; simpl.
  - reflexivity.
  - destruct (Nat.lt_ge_cases m depth) as [Hlt|Hge].
    + assert (E1 : m <? S depth = true) by (apply Nat.ltb_lt; lia).
      assert (E2 : m <? depth = true) by (apply Nat.ltb_lt; lia).
      rewrite E1, E2; simpl; rewrite E2; reflexivity.
    + destruct (Nat.eq_dec m depth) as [->|Hgt].
      * assert (E1 : depth <? S depth = true) by (apply Nat.ltb_lt; lia).
        assert (E2 : depth <? depth = false) by (apply Nat.ltb_ge; lia).
        rewrite E1, E2; simpl; rewrite E2, Nat.eqb_refl, Nat.sub_diag; reflexivity.
      * assert (E1 : m <? S depth = false) by (apply Nat.ltb_ge; lia).
        assert (E2 : m <? depth = false) by (apply Nat.ltb_ge; lia).
        rewrite E1, E2.
        assert (Hsub : m - depth = S (m - S depth)) by lia.
        rewrite Hsub; simpl.
        destruct (nth_error env (m - S depth)) as [v'|] eqn:Hnth; simpl; [reflexivity|].
        assert (Hlen : length env <= m - S depth).
        { apply nth_error_None; exact Hnth. }
        assert (Elt : m - length env <? depth = false) by (apply Nat.ltb_ge; lia).
        assert (Eeq : m - length env =? depth = false) by (apply Nat.eqb_neq; lia).
        rewrite Elt, Eeq; f_equal; lia.
  - f_equal; rewrite map_map.
    induction args as [|a tl IHl]; simpl; [reflexivity|].
    inversion IH as [|? ? Ha Htl]; subst.
    f_equal; [exact Ha|exact (IHl Htl)].
Qed.

Lemma subst_proc_val_comm : forall env v depth P,
  subst_expression_in_process depth depth (Val v) (subst_env_proc env (S depth) P) =
    subst_env_proc (v :: env) depth P.
Proof.
  intros env v depth P; revert depth.
  induction P using process_deep_ind; intros depth; simpl; f_equal;
    try apply subst_expr_val_comm; try apply IHP; try apply IHP1; try apply IHP2;
    try (rewrite map_map; apply map_ext; intro e; apply subst_expr_val_comm);
    try (induction H; simpl; [f_equal; apply H | f_equal; [f_equal; apply H | exact IHSForall] | f_equal; exact IHSForall]).
Qed.

Lemma subst_env_var_hit : forall env depth k v,
  nth_error env k = Some v ->
  subst_env env depth (Var (depth + k)) = Val v.
Proof.
  intros env depth k v Hnth; simpl.
  assert (E : depth + k <? depth = false) by (apply Nat.ltb_ge; lia).
  rewrite E; replace (depth + k - depth) with k by lia; rewrite Hnth; reflexivity.
Qed.

Lemma subst_env_val : forall env depth v,
  subst_env env depth (Val v) = Val v.
Proof. reflexivity. Qed.

Lemma subst_env_op : forall env depth op args,
  subst_env env depth (Op op args) = Op op (map (subst_env env depth) args).
Proof. reflexivity. Qed.

Lemma subst_env_proc_send : forall env depth pt l e P,
  subst_env_proc env depth (p_send pt l e P) =
    p_send pt l (subst_env env depth e) (subst_env_proc env depth P).
Proof. reflexivity. Qed.

Lemma subst_env_proc_recv : forall env depth pt xs,
  subst_env_proc env depth (p_recv pt xs) =
    p_recv pt (smap (subst_env_proc env (S depth)) xs).
Proof. reflexivity. Qed.

Lemma subst_env_proc_newq : forall env depth P,
  subst_env_proc env depth (p_newq P) = p_newq (subst_env_proc env (S depth) P).
Proof. reflexivity. Qed.

Lemma subst_env_proc_unitary : forall env depth n U lz P,
  subst_env_proc env depth (p_unitary n U lz P) =
    p_unitary n U (map (subst_env env depth) lz) (subst_env_proc env depth P).
Proof. reflexivity. Qed.

Lemma subst_env_proc_measure : forall env depth z P,
  subst_env_proc env depth (p_measure z P) =
    p_measure (subst_env env depth z) (subst_env_proc env (S depth) P).
Proof. reflexivity. Qed.

Lemma subst_env_proc_ite : forall env depth e P1 P0,
  subst_env_proc env depth (p_ite e P1 P0) =
    p_ite (subst_env env depth e) (subst_env_proc env depth P1) (subst_env_proc env depth P0).
Proof. reflexivity. Qed.

Lemma subst_env_proc_end : forall env depth lz,
  subst_env_proc env depth (p_end lz) = p_end (map (subst_env env depth) lz).
Proof. reflexivity. Qed.

Lemma subst_expr_val_0_as_env : forall v P,
  subst_expression_in_process 0 0 (Val v) P = subst_env_proc (v :: nil) 0 P.
Proof.
  intros v P.
  rewrite <- (subst_env_proc_nil 1 P) at 1.
  apply subst_proc_val_comm.
Qed.
