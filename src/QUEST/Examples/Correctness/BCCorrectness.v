(** * Functional Correctness of Quantum Bit Commitment (Arbitrary Input States)
    ==========================================================================

    Proves [CorrectnessSpecs.BitCommitment_correct_spec] with zero [Admitted]
    proofs and zero new axioms, for any committed bit [x], any encoding bit
    string [xs], any guess [g], and any well-formed starting quantum state of
    any dimension [N >= 0] (with arbitrary spectator qubits and entanglement).
*)

From SQIR Require Import SQIR UnitaryOps.
Require Import Reals Nat Bool List Lia.
Require Import Automation FMap header Primitives Process ExamplesHelpers.
Require Import FunctionalCorrectnessHelpers StateSpecHelpers CorrectnessSpecs.
Require Import BasisSemantics StepSemantics.
Require BitCommitment.

Local Open Scope nat_scope.

Module BC := BitCommitment.

(** ** 1. Closedness of Recursive Bit Commitment Sub-Processes *)

Lemma subst_env_proc_send_all : forall env depth p xs P,
  subst_env_proc env depth (BC.send_all p xs P) =
    BC.send_all p (map (subst_env env depth) xs) (subst_env_proc env depth P).
Proof.
  induction xs as [|e tl IH]; intros P; simpl; [reflexivity|].
  f_equal; apply IH.
Qed.

Lemma map_subst_env_bools : forall env depth ys,
  map (subst_env env depth) (map (fun b => Val (Primitives.Bool b)) ys) =
    map (fun b => Val (Primitives.Bool b)) ys.
Proof.
  induction ys as [|b tl IH]; simpl; [reflexivity|f_equal; exact IH].
Qed.

Lemma subst_env_proc_P_A_rec : forall env depth x xs ys,
  subst_env_proc env depth (BC.P_A_rec x xs ys) = BC.P_A_rec x xs ys.
Proof.
  intros env depth x xs ys; revert depth.
  induction xs as [|x' xs' IH]; intro depth; simpl.
  - rewrite subst_env_proc_send_all, map_subst_env_bools; reflexivity.
  - destruct x', x; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma subst_expr_send_all_bools_at : forall k d v p ys P,
  subst_expression_in_process k d (Val v) (BC.send_all p (map (fun b => Val (Primitives.Bool b)) ys) P) =
    BC.send_all p (map (fun b => Val (Primitives.Bool b)) ys) (subst_expression_in_process k d (Val v) P).
Proof.
  intros k d v p ys; induction ys as [|b tl IH]; intro P; simpl; [reflexivity|f_equal; apply IH].
Qed.

Lemma subst_expr_P_A_rec_at : forall k d v x xs ys,
  subst_expression_in_process k d (Val v) (BC.P_A_rec x xs ys) = BC.P_A_rec x xs ys.
Proof.
  intros k d v x xs ys; revert k d.
  induction xs as [|x' xs' IH]; intros k d; simpl.
  - rewrite subst_expr_send_all_bools_at; reflexivity.
  - destruct x', x; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma subst_expr_P_A_rec : forall v x xs ys,
  subst_expression_in_process 0 0 (Val v) (BC.P_A_rec x xs ys) = BC.P_A_rec x xs ys.
Proof.
  intros v x xs ys; exact (subst_expr_P_A_rec_at 0 0 v x xs ys).
Qed.

Lemma subst_env_proc_P_R : forall env depth n,
  subst_env_proc env depth (BC.P_R n) = BC.P_R n.
Proof.
  intros env depth n; revert depth.
  induction n as [|n' IH]; intro depth; simpl; [reflexivity|].
  f_equal; rewrite IH; reflexivity.
Qed.

Lemma subst_expr_P_R_at : forall k d v n,
  subst_expression_in_process k d (Val v) (BC.P_R n) = BC.P_R n.
Proof.
  intros k d v n; revert k d.
  induction n as [|n' IH]; intros k d; simpl; [reflexivity|].
  f_equal; rewrite IH; reflexivity.
Qed.

Lemma subst_expr_P_R : forall v n,
  subst_expression_in_process 0 0 (Val v) (BC.P_R n) = BC.P_R n.
Proof.
  intros v n; exact (subst_expr_P_R_at 0 0 v n).
Qed.

Lemma subst_env_proc_BC_send_all_bools : forall env depth p ys P,
  subst_env_proc env depth (BC.send_all p (map (fun b => Val (Primitives.Bool b)) ys) P) =
    BC.send_all p (map (fun b => Val (Primitives.Bool b)) ys) (subst_env_proc env depth P).
Proof.
  intros; rewrite subst_env_proc_send_all, map_subst_env_bools; reflexivity.
Qed.

(** ** 2. Product-Ancilla Quantum Register Invariant *)

Definition anc_entry := (qubit_reference * participant * (bool -> Complex.C))%type.

Fixpoint prod_ancs (base : nat) (ancs : list anc_entry) (g : nat -> bool) : Complex.C :=
  match ancs with
  | nil => Complex.C1
  | (_, _, f) :: tl => (f (g base) * prod_ancs (S base) tl g)%C
  end.

Lemma prod_ancs_ext : forall base ancs g1 g2,
  (forall w, base <= w < base + length ancs -> g1 w = g2 w) ->
  prod_ancs base ancs g1 = prod_ancs base ancs g2.
Proof.
  intros base ancs; revert base.
  induction ancs as [|[[q p] f] tl IH]; intros base g1 g2 Heq; simpl in *; [reflexivity|].
  rewrite (Heq base) by lia.
  f_equal; apply IH; intros w Hw; apply Heq; lia.
Qed.

Lemma prod_ancs_app : forall base ancs1 ancs2 g,
  prod_ancs base (ancs1 ++ ancs2) g =
    (prod_ancs base ancs1 g * prod_ancs (base + length ancs1) ancs2 g)%C.
Proof.
  intros base ancs1; revert base.
  induction ancs1 as [|[[q p] f] tl IH]; intros base ancs2 g; simpl.
  - rewrite Nat.add_0_r; lca.
  - rewrite IH; replace (S base + length tl) with (base + S (length tl)) by lia; lca.
Qed.

Lemma prod_ancs_shift_ins : forall idx base tl b g,
  idx < base ->
  prod_ancs base tl (ins_bit idx b g) = prod_ancs (Nat.pred base) tl g.
Proof.
  intros idx base tl; revert base.
  induction tl as [|[[q p] f] tl IH]; intros base b g Hlt; simpl; [reflexivity|].
  rewrite ins_bit_gt by lia.
  f_equal; [do 2 f_equal; lia|].
  replace (S (Nat.pred base)) with (Nat.pred (S base)) by lia.
  apply IH; lia.
Qed.

Lemma prod_ancs_ins_bit : forall base ancs k e b g,
  nth_error ancs k = Some e ->
  prod_ancs base ancs (ins_bit (base + k) b g) =
    (snd e b * prod_ancs base (firstn k ancs ++ skipn (S k) ancs) g)%C.
Proof.
  intros base ancs; revert base.
  induction ancs as [|[[q p] f] tl IH]; intros base [|k'] e b g Hnth; simpl in *; try discriminate.
  - inversion Hnth; subst e; simpl.
    rewrite Nat.add_0_r, ins_bit_eq.
    f_equal; exact (prod_ancs_shift_ins base (S base) tl b g ltac:(lia)).
  - rewrite ins_bit_lt by lia.
    replace (base + S k') with (S base + k') by lia.
    rewrite (IH (S base) k' e b g Hnth); lca.
Qed.

Definition ancs_map_ok (qs0 qs : quantum_state) (ancs : list anc_entry) : Prop :=
  let N := qstate_dim qs0 in
  qstate_dim qs = N + length ancs /\
  NoDup (map (fun '(q, _, _) => q) ancs) /\
  (forall r owner idx, qstate_map qs0 r = Some (owner, idx) ->
     qstate_map qs r = Some (owner, idx)) /\
  (forall k q owner f, nth_error ancs k = Some (q, owner, f) ->
     qstate_map qs0 q = None /\ qstate_map qs q = Some (owner, N + k)) /\
  (forall r, qstate_map qs0 r = None ->
     ~ In r (map (fun '(q, _, _) => q) ancs) ->
     qstate_map qs r = None).

Definition ancs_qamp (qs0 qs : quantum_state) (ancs : list anc_entry) : Prop :=
  let N := qstate_dim qs0 in
  let v0 := qstate_vec qs0 in
  exists (c : Complex.C) (Hdim : qstate_dim qs = N + length ancs),
    c <> Complex.C0 /\
    forall g, amp (N + length ancs) (transport_state_vector Hdim (qstate_vec qs)) g =
      (c * amp N v0 g * prod_ancs N ancs g)%C.

Definition ket0_fn (b : bool) : Complex.C := if b then Complex.C0 else Complex.C1.

Lemma ancs_lookup_idx : forall qs0 qs ancs q owner f,
  ancs_map_ok qs0 qs ancs ->
  In (q, owner, f) ancs ->
  exists k, nth_error ancs k = Some (q, owner, f) /\
            qstate_map qs0 q = None /\
            qstate_map qs q = Some (owner, qstate_dim qs0 + k).
Proof.
  intros qs0 qs ancs q owner f [_ [_ [_ [Hnth _]]]] Hin.
  apply In_nth_error in Hin as [k Hk].
  exists k; split; [exact Hk|exact (Hnth k q owner f Hk)].
Qed.

Lemma ancs_nth_eq : forall (ancs : list anc_entry) k1 k2 q owner1 f1 owner2 f2,
  NoDup (map (fun '(q', _, _) => q') ancs) ->
  nth_error ancs k1 = Some (q, owner1, f1) ->
  nth_error ancs k2 = Some (q, owner2, f2) ->
  k1 = k2 /\ owner1 = owner2 /\ f1 = f2.
Proof.
  induction ancs as [|[[qh ph] fh] tl IH]; intros [|k1'] [|k2'] q o1 f1 o2 f2 Hnd H1 H2; simpl in *; try discriminate.
  - inversion H1; inversion H2; subst; auto.
  - inversion Hnd as [|? ? Hni _]; subst; inversion H1; subst.
    exfalso; apply Hni.
    apply nth_error_In in H2; apply in_map_iff; exists (q, o2, f2); auto.
  - inversion Hnd as [|? ? Hni _]; subst; inversion H2; subst.
    exfalso; apply Hni.
    apply nth_error_In in H1; apply in_map_iff; exists (q, o1, f1); auto.
  - inversion Hnd as [|? ? _ Hnd']; subst.
    destruct (IH k1' k2' q o1 f1 o2 f2 Hnd' H1 H2) as [-> [-> ->]]; auto.
Qed.

Lemma ancs_newq_ok : forall qs0 qs qs' ancs p q_new,
  ancs_map_ok qs0 qs ancs ->
  ~ In q_new (map fst (elems qubit_reference (participant * nat) (qstate_map qs))) ->
  qstate_dim qs' = S (qstate_dim qs) ->
  qstate_map qs' q_new = Some (p, qstate_dim qs) ->
  (forall r, r <> q_new -> qstate_map qs' r = qstate_map qs r) ->
  ancs_map_ok qs0 qs' (ancs ++ (q_new, p, ket0_fn) :: nil).
Proof.
  intros qs0 qs qs' ancs p q_new [Hdim [Hnd [Hspec [Hanc Hnone]]]] Hfresh Hdim' Hq' Hneq'.
  assert (Hq0 : qstate_map qs0 q_new = None).
  { destruct (qstate_map qs0 q_new) as [[ow idx]|] eqn:E; [|reflexivity].
    exfalso; apply Hfresh; apply in_map_iff; exists (q_new, (ow, idx)); split; [reflexivity|].
    apply (proj2 (proj2 (specs _ _ _) q_new (ow, idx))); exact (Hspec _ _ _ E). }
  assert (Hni : ~ In q_new (map (fun '(q, _, _) => q) ancs)).
  { intro Hin; apply in_map_iff in Hin as [[[q' ow'] f'] [Heq Hin]]. simpl in Heq; subst q'.
    apply In_nth_error in Hin as [k Hk].
    destruct (Hanc k q_new ow' f' Hk) as [_ Hlk].
    apply Hfresh; apply in_map_iff; exists (q_new, (ow', qstate_dim qs0 + k)); split; [reflexivity|].
    apply (proj2 (proj2 (specs _ _ _) q_new _)); exact Hlk. }
  unfold ancs_map_ok; split; [|split; [|split; [|split]]].
  - rewrite length_app; simpl; lia.
  - rewrite map_app; simpl.
    clear - Hnd Hni; induction ancs as [|[[q0 ow0] f0] tl IH]; simpl in *.
    + constructor; [auto|constructor].
    + inversion Hnd; subst; constructor.
      * intro Hin; apply in_app_or in Hin as [Hin|[Heq|[]]]; [auto|subst; apply Hni; left; reflexivity].
      * apply IH; [assumption|intro Hin; apply Hni; right; exact Hin].
  - intros r ow idx Hr.
    assert (Hrne : r <> q_new) by (intro Heq; subst; congruence).
    rewrite Hneq' by exact Hrne; exact (Hspec r ow idx Hr).
  - intros k0 q0 ow0 f0 Hk0.
    destruct (Nat.lt_ge_cases k0 (length ancs)) as [Hlt|Hge].
    + rewrite nth_error_app1 in Hk0 by exact Hlt.
      destruct (Hanc k0 q0 ow0 f0 Hk0) as [H0 Hq].
      assert (Hqne : q0 <> q_new) by (intro Heq; subst; apply Hni; apply nth_error_In in Hk0; apply in_map_iff; exists (q_new, ow0, f0); auto).
      split; [exact H0|rewrite Hneq' by exact Hqne; exact Hq].
    + rewrite nth_error_app2 in Hk0 by exact Hge.
      destruct (k0 - length ancs) as [|d] eqn:Ed; simpl in Hk0; [|destruct d; discriminate].
      inversion Hk0; subst q0 ow0 f0.
      assert (Hk_eq : k0 = length ancs) by lia; subst k0.
      split; [exact Hq0|rewrite <- Hdim; exact Hq'].
  - intros r Hr0 Hrni.
    rewrite map_app in Hrni; simpl in Hrni.
    assert (Hrne : r <> q_new) by (intro Heq; subst; apply Hrni; apply in_or_app; right; left; reflexivity).
    assert (Hrni' : ~ In r (map (fun '(q, _, _) => q) ancs)) by (intro Hin; apply Hrni; apply in_or_app; left; exact Hin).
    rewrite Hneq' by exact Hrne; exact (Hnone r Hr0 Hrni').
Qed.

Lemma ancs_newq_qamp : forall qs0 qs qs' ancs p q_new Hdim',
  ancs_qamp qs0 qs ancs ->
  (forall f, amp (S (qstate_dim qs)) (transport_state_vector Hdim' (qstate_vec qs')) f =
     if f (qstate_dim qs) then Complex.C0 else amp (qstate_dim qs) (qstate_vec qs) f) ->
  ancs_qamp qs0 qs' (ancs ++ (q_new, p, ket0_fn) :: nil).
Proof.
  intros qs0 qs qs' ancs p q_new Hdim' [c [Hdim [Hc Hamp]]] Hamp'.
  assert (Hdim_new : qstate_dim qs' = qstate_dim qs0 + length (ancs ++ (q_new, p, ket0_fn) :: nil)).
  { rewrite length_app; simpl; lia. }
  exists c, Hdim_new; split; [exact Hc|intro g].
  rewrite amp_transport_state_vector.
  pose proof (Hamp' g) as H1; rewrite amp_transport_state_vector in H1.
  pose proof (Hamp g) as H0; rewrite amp_transport_state_vector in H0.
  rewrite prod_ancs_app; simpl.
  replace (qstate_dim qs0 + length (ancs ++ (q_new, p, ket0_fn) :: nil)) with (S (qstate_dim qs)) by (rewrite length_app; simpl; lia).
  rewrite H1, H0, Hdim.
  unfold ket0_fn; destruct (g (qstate_dim qs0 + length ancs)); lca.
Qed.

Lemma ancs_update_nth_ok : forall qs0 qs qs' ancs k q old new f f',
  ancs_map_ok qs0 qs ancs ->
  nth_error ancs k = Some (q, old, f) ->
  qstate_dim qs' = qstate_dim qs ->
  qstate_map qs' q = Some (new, qstate_dim qs0 + k) ->
  (forall r, r <> q -> qstate_map qs' r = qstate_map qs r) ->
  ancs_map_ok qs0 qs' (firstn k ancs ++ (q, new, f') :: skipn (S k) ancs).
Proof.
  intros qs0 qs qs' ancs k q old new f f' [Hdim [Hnd [Hspec [Hanc Hnone]]]] Hk Hdim' Hq' Hneq'.
  set (ancs' := firstn k ancs ++ (q, new, f') :: skipn (S k) ancs).
  assert (Hk_lt : k < length ancs) by (apply nth_error_Some; congruence).
  assert (Hsplit : ancs = firstn k ancs ++ (q, old, f) :: skipn (S k) ancs).
  { rewrite <- (firstn_skipn k ancs) at 1; f_equal.
    clear - Hk; revert ancs k Hk; induction ancs as [|hd tl IH]; intros [|k'] Hk; simpl in *; try discriminate.
    - inversion Hk; reflexivity.
    - exact (IH k' Hk). }
  assert (Hlen' : length ancs' = length ancs).
  { transitivity (length (firstn k ancs ++ (q, old, f) :: skipn (S k) ancs));
    [unfold ancs'; rewrite !length_app; reflexivity|f_equal; symmetry; exact Hsplit]. }
  assert (Hkeys : map (fun '(q0, _, _) => q0) ancs' = map (fun '(q0, _, _) => q0) ancs).
  { transitivity (map (fun '(q0, _, _) => q0) (firstn k ancs ++ (q, old, f) :: skipn (S k) ancs));
    [unfold ancs'; rewrite !map_app; reflexivity|f_equal; symmetry; exact Hsplit]. }
  unfold ancs_map_ok; split; [|split; [|split; [|split]]].
  - rewrite Hlen'; lia.
  - rewrite Hkeys; exact Hnd.
  - intros r ow idx Hr.
    assert (H0 : qstate_map qs0 q = None) by exact (proj1 (Hanc k q old f Hk)).
    assert (Hrne : r <> q) by (intro Heq; subst; congruence).
    rewrite Hneq' by exact Hrne; exact (Hspec r ow idx Hr).
  - intros j qj owj fj Hj.
    destruct (Nat.lt_ge_cases j k) as [Hlt|Hge].
    + unfold ancs' in Hj; rewrite nth_error_app1 in Hj by (rewrite length_firstn; lia).
      rewrite nth_error_firstn in Hj.
      rewrite (proj2 (Nat.ltb_lt _ _) Hlt) in Hj.
      destruct (Hanc j qj owj fj Hj) as [H0 Hqj].
      assert (Hqjne : qj <> q).
      { intro Heq; subst qj; destruct (ancs_nth_eq ancs j k q owj fj old f Hnd Hj Hk) as [-> _]; lia. }
      split; [exact H0|rewrite Hneq' by exact Hqjne; exact Hqj].
    + destruct (Nat.eq_dec j k) as [->|Hgt].
      * unfold ancs' in Hj; rewrite nth_error_app2 in Hj by (rewrite length_firstn; lia).
        rewrite length_firstn, Nat.min_l in Hj by lia; rewrite Nat.sub_diag in Hj; simpl in Hj.
        inversion Hj; subst qj owj fj.
        split; [exact (proj1 (Hanc k q old f Hk))|exact Hq'].
      * unfold ancs' in Hj; rewrite nth_error_app2 in Hj by (rewrite length_firstn; lia).
        rewrite length_firstn, Nat.min_l in Hj by lia.
        replace (j - k) with (S (j - S k)) in Hj by lia; cbn [nth_error] in Hj.
        rewrite nth_error_skipn in Hj.
        replace (S k + (j - S k)) with j in Hj by lia.
        destruct (Hanc j qj owj fj Hj) as [H0 Hqj].
        assert (Hqjne : qj <> q).
        { intro Heq; subst qj; destruct (ancs_nth_eq ancs j k q owj fj old f Hnd Hj Hk) as [-> _]; lia. }
        split; [exact H0|rewrite Hneq' by exact Hqjne; exact Hqj].
  - intros r Hr0 Hrni.
    rewrite Hkeys in Hrni.
    assert (Hrne : r <> q) by (intro Heq; subst; apply Hrni; apply nth_error_In in Hk; apply in_map_iff; exists (q, old, f); auto).
    rewrite Hneq' by exact Hrne; exact (Hnone r Hr0 Hrni).
Qed.

Lemma ancs_transfer_qamp : forall qs0 qs qs' ancs k q old new f Hdim',
  ancs_qamp qs0 qs ancs ->
  nth_error ancs k = Some (q, old, f) ->
  (forall g, amp (qstate_dim qs) (transport_state_vector Hdim' (qstate_vec qs')) g =
     amp (qstate_dim qs) (qstate_vec qs) g) ->
  ancs_qamp qs0 qs' (firstn k ancs ++ (q, new, f) :: skipn (S k) ancs).
Proof.
  intros qs0 qs qs' ancs k q old new f Hdim' [c [Hdim [Hc Hamp]]] Hk Hamp'.
  assert (Hk_lt : k < length ancs) by (apply nth_error_Some; congruence).
  assert (Hlen' : length (firstn k ancs ++ (q, new, f) :: skipn (S k) ancs) = length ancs).
  { rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; lia. }
  assert (Hdim_new : qstate_dim qs' = qstate_dim qs0 + length (firstn k ancs ++ (q, new, f) :: skipn (S k) ancs)) by lia.
  exists c, Hdim_new; split; [exact Hc|intro g].
  rewrite amp_transport_state_vector.
  pose proof (Hamp' g) as H1; rewrite amp_transport_state_vector in H1.
  assert (Hamp0 : forall gx, amp (qstate_dim qs) (qstate_vec qs) gx = (c * amp (qstate_dim qs0) (qstate_vec qs0) gx * prod_ancs (qstate_dim qs0) ancs gx)%C) by (intro gx; pose proof (Hamp gx) as Ht; rewrite amp_transport_state_vector in Ht; exact Ht); clear Hamp; rename Hamp0 into Hamp.
  rewrite H1, (Hamp g); f_equal.
      assert (Hsplit : ancs = firstn k ancs ++ (q, old, f) :: skipn (S k) ancs).
      { rewrite <- (firstn_skipn k ancs) at 1; f_equal.
        clear - Hk; revert ancs k Hk; induction ancs as [|hd tl IH]; intros [|k'] Hk; simpl in *; try discriminate.
        - inversion Hk; reflexivity.
        - exact (IH k' Hk). }
      rewrite Hsplit at 1; rewrite !prod_ancs_app; simpl; reflexivity.
Qed.

Lemma ancs_u1_qamp : forall qs0 qs qs' ancs k q p f op Hdim',
  ancs_qamp qs0 qs ancs ->
  nth_error ancs k = Some (q, p, f) ->
  (forall g, amp (qstate_dim qs) (transport_state_vector Hdim' (qstate_vec qs')) g =
     amp (qstate_dim qs)
       (uc_eval (match op with
                 | OpH => @SQIR.H (qstate_dim qs) (qstate_dim qs0 + k)
                 | OpS => @SQIR.P (qstate_dim qs) (qstate_dim qs0 + k)
                 | OpT => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + k)
                 end) × qstate_vec qs) g) ->
  ancs_qamp qs0 qs' (firstn k ancs ++ (q, p, apply_u1_fn op f) :: skipn (S k) ancs).
Proof.
  intros qs0 qs qs' ancs k q p f op Hdim' [c [Hdim [Hc Hamp]]] Hk Hamp'.
  assert (Hk_lt : k < length ancs) by (apply nth_error_Some; congruence).
  assert (Hsplit : ancs = firstn k ancs ++ (q, p, f) :: skipn (S k) ancs).
  { rewrite <- (firstn_skipn k ancs) at 1; f_equal.
    clear - Hk; revert ancs k Hk; induction ancs as [|hd tl IH]; intros [|k'] Hk; simpl in *; try discriminate.
    - inversion Hk; reflexivity.
    - exact (IH k' Hk). }
  assert (Hlen' : length (firstn k ancs ++ (q, p, apply_u1_fn op f) :: skipn (S k) ancs) = length ancs).
  { rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; lia. }
  assert (Hdim_new : qstate_dim qs' = qstate_dim qs0 + length (firstn k ancs ++ (q, p, apply_u1_fn op f) :: skipn (S k) ancs)) by lia.
  exists c, Hdim_new; split; [exact Hc|intro g].
  assert (Hamp0 : forall gx, amp (qstate_dim qs) (qstate_vec qs) gx = (c * amp (qstate_dim qs0) (qstate_vec qs0) gx * prod_ancs (qstate_dim qs0) ancs gx)%C) by (intro gx; pose proof (Hamp gx) as Ht; rewrite amp_transport_state_vector in Ht; exact Ht); clear Hamp; rename Hamp0 into Hamp.
  set (w := qstate_dim qs0 + k).
  assert (Hw_lt : w < qstate_dim qs) by lia.
  assert (Hlen_first : length (firstn k ancs) = k) by (rewrite length_firstn; lia).
  pose proof (Hamp' g) as H1.
  rewrite amp_transport_state_vector in H1.
  rewrite amp_transport_state_vector.
  assert (Hrest_inv : forall b0,
    (c * amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g w b0) *
     prod_ancs (qstate_dim qs0) (firstn k ancs) (upd_bit g w b0) *
     prod_ancs (S w) (skipn (S k) ancs) (upd_bit g w b0))%C =
    (c * amp (qstate_dim qs0) (qstate_vec qs0) g *
     prod_ancs (qstate_dim qs0) (firstn k ancs) g *
     prod_ancs (S w) (skipn (S k) ancs) g)%C).
  { intro b0; f_equal; [f_equal|].
    - f_equal; apply amp_ext; intros j Hj; apply upd_bit_neq; lia.
    - apply prod_ancs_ext; intros j Hj; apply upd_bit_neq; lia.
    - apply prod_ancs_ext; intros j Hj; apply upd_bit_neq; lia. }
  rewrite H1.
  assert (Hprod_at : forall g0,
    prod_ancs (qstate_dim qs0) ancs g0 =
      (prod_ancs (qstate_dim qs0) (firstn k ancs) g0 * f (g0 w) * prod_ancs (S w) (skipn (S k) ancs) g0)%C).
  { intro g0; rewrite Hsplit at 1; rewrite prod_ancs_app; simpl; rewrite Hlen_first; unfold w; lca. }
  assert (Hprod_new :
    prod_ancs (qstate_dim qs0) (firstn k ancs ++ (q, p, apply_u1_fn op f) :: skipn (S k) ancs) g =
      (prod_ancs (qstate_dim qs0) (firstn k ancs) g * apply_u1_fn op f (g w) * prod_ancs (S w) (skipn (S k) ancs) g)%C).
  { rewrite prod_ancs_app; simpl; rewrite Hlen_first; unfold w; lca. }
  rewrite Hprod_new.
  assert (Hv_eq : forall g0,
    amp (qstate_dim qs) (qstate_vec qs) g0 =
      (c * amp (qstate_dim qs0) (qstate_vec qs0) g0 * prod_ancs (qstate_dim qs0) (firstn k ancs) g0 *
       prod_ancs (S w) (skipn (S k) ancs) g0 * f (g0 w))%C).
  { intro g0; rewrite (Hamp g0), Hprod_at; lca. }
  destruct op; simpl.
  - rewrite amp_UH by exact Hw_lt; fold w.
    rewrite !Hv_eq; rewrite !upd_bit_eq; rewrite !Hrest_inv; destruct (g w); lca.
  - rewrite amp_US by exact Hw_lt; fold w.
    rewrite Hv_eq; destruct (g w); lca.
  - rewrite amp_UT by exact Hw_lt; fold w.
    rewrite Hv_eq; destruct (g w); lca.
Qed.

Lemma ancs_meas_ok : forall qs0 qs qs' ancs k q p f,
  ancs_map_ok qs0 qs ancs ->
  nth_error ancs k = Some (q, p, f) ->
  qstate_dim qs' = Nat.pred (qstate_dim qs) ->
  qstate_map qs' = remove_and_reindex_qubit_map (qstate_map qs) q (qstate_dim qs0 + k) ->
  ancs_map_ok qs0 qs' (firstn k ancs ++ skipn (S k) ancs).
Proof.
  intros qs0 qs qs' ancs k q p f [Hdim [Hnd [Hspec [Hanc Hnone]]]] Hk Hdim' Hmap'.
  assert (Hk_lt : k < length ancs) by (apply nth_error_Some; congruence).
  set (ancs' := firstn k ancs ++ skipn (S k) ancs).
  assert (Hlen' : length ancs' = Nat.pred (length ancs)).
  { unfold ancs'; rewrite length_app, length_firstn, length_skipn; lia. }
  assert (Hsplit : ancs = firstn k ancs ++ (q, p, f) :: skipn (S k) ancs).
  { rewrite <- (firstn_skipn k ancs) at 1; f_equal.
    clear - Hk; revert ancs k Hk; induction ancs as [|hd tl IH]; intros [|k'] Hk; simpl in *; try discriminate.
    - inversion Hk; reflexivity.
    - exact (IH k' Hk). }
  assert (Hq0 : qstate_map qs0 q = None) by exact (proj1 (Hanc k q p f Hk)).
  unfold ancs_map_ok; split; [|split; [|split; [|split]]].
  - lia.
  - rewrite Hsplit in Hnd; rewrite !map_app in Hnd; simpl in Hnd.
    unfold ancs'; rewrite map_app.
    apply NoDup_remove_1 in Hnd; exact Hnd.
  - intros r ow idx Hr.
    assert (Hrne : r <> q) by (intro Heq; subst; congruence).
    assert (Hidx_lt : idx < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 r ow idx Hr).
    rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hrne.
    rewrite (Hspec r ow idx Hr); cbn [option_map]; unfold shift_qubit_index; cbn [fst snd]; rewrite shift_wire_index_lt by lia; reflexivity.
  - intros j qj owj fj Hj.
    destruct (Nat.lt_ge_cases j k) as [Hlt|Hge].
    + unfold ancs' in Hj; rewrite nth_error_app1 in Hj by (rewrite length_firstn; lia).
      rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Hlt) in Hj.
      destruct (Hanc j qj owj fj Hj) as [H0 Hqj].
      assert (Hqjne : qj <> q) by (intro Heq; subst qj; destruct (ancs_nth_eq ancs j k q owj fj p f Hnd Hj Hk) as [-> _]; lia).
      split; [exact H0|].
      rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hqjne; rewrite Hqj; cbn [option_map]; unfold shift_qubit_index; cbn [fst snd].
      rewrite shift_wire_index_lt by lia; reflexivity.
    + unfold ancs' in Hj; rewrite nth_error_app2 in Hj by (rewrite length_firstn; lia).
      rewrite length_firstn, Nat.min_l in Hj by lia.
      rewrite nth_error_skipn in Hj.
      replace (S k + (j - k)) with (S j) in Hj by lia.
      destruct (Hanc (S j) qj owj fj Hj) as [H0 Hqj].
      assert (Hqjne : qj <> q) by (intro Heq; subst qj; destruct (ancs_nth_eq ancs (S j) k q owj fj p f Hnd Hj Hk) as [? _]; lia).
      split; [exact H0|].
      rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hqjne; rewrite Hqj; cbn [option_map]; unfold shift_qubit_index; cbn [fst snd].
      rewrite shift_wire_index_gt by lia; f_equal; f_equal; lia.
  - intros r Hr0 Hrni.
    destruct (qr_dec r q) as [->|Hrne].
    + rewrite Hmap', remove_and_reindex_lookup_eq; reflexivity.
    + rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hrne.
      assert (Hrni' : ~ In r (map (fun '(q0, _, _) => q0) ancs)).
      { intro Hin; rewrite Hsplit, map_app in Hin; simpl in Hin.
        apply in_app_or in Hin as [H1|[Heq|H2]];
          [apply Hrni; unfold ancs'; rewrite map_app; apply in_or_app; left; exact H1
          |congruence
          |apply Hrni; unfold ancs'; rewrite map_app; apply in_or_app; right; exact H2]. }
      rewrite (Hnone r Hr0 Hrni'); reflexivity.
Qed.

Lemma ancs_meas_qamp : forall qs0 qs qs' ancs k q p f b rem Hdim_r Hdim_r' cm,
  ancs_qamp qs0 qs ancs ->
  nth_error ancs k = Some (q, p, f) ->
  cm <> Complex.C0 ->
  (exists g0, g0 (qstate_dim qs0 + k) = b /\
     amp (S rem) (transport_state_vector Hdim_r (qstate_vec qs)) g0 <> Complex.C0) ->
  (forall g, amp rem (transport_state_vector Hdim_r' (qstate_vec qs')) g =
     (cm * amp (S rem) (transport_state_vector Hdim_r (qstate_vec qs))
             (ins_bit (qstate_dim qs0 + k) b g))%C) ->
  f b <> Complex.C0 /\
  ancs_qamp qs0 qs' (firstn k ancs ++ skipn (S k) ancs).
Proof.
  intros qs0 qs qs' ancs k q p f b rem Hdim_r Hdim_r' cm
    [c [Hdim [Hc Hamp]]] Hk Hcm [g0 [Hg0b Hg0nz]] Hamp'.
  assert (Hk_lt : k < length ancs) by (apply nth_error_Some; congruence).
  assert (Hfb : f b <> Complex.C0).
  { intro Hz; apply Hg0nz.
    rewrite amp_transport_state_vector.
    assert (Hamp0 : forall gx, amp (qstate_dim qs) (qstate_vec qs) gx = (c * amp (qstate_dim qs0) (qstate_vec qs0) gx * prod_ancs (qstate_dim qs0) ancs gx)%C) by (intro gx; pose proof (Hamp gx) as Ht; rewrite amp_transport_state_vector in Ht; exact Ht); clear Hamp; rename Hamp0 into Hamp.
    rewrite (Hamp g0).
    assert (Hsplit : ancs = firstn k ancs ++ (q, p, f) :: skipn (S k) ancs).
    { rewrite <- (firstn_skipn k ancs) at 1; f_equal.
      clear - Hk; revert ancs k Hk; induction ancs as [|hd tl IH]; intros [|k'] Hk; simpl in *; try discriminate.
      - inversion Hk; reflexivity.
      - exact (IH k' Hk). }
    rewrite Hsplit, prod_ancs_app; simpl.
    rewrite length_firstn, Nat.min_l by lia.
    rewrite Hg0b, Hz; lca. }
  split; [exact Hfb|].
  assert (Hlen' : length (firstn k ancs ++ skipn (S k) ancs) = Nat.pred (length ancs)).
  { rewrite length_app, length_firstn, length_skipn; lia. }
  assert (Hdim_new : qstate_dim qs' = qstate_dim qs0 + length (firstn k ancs ++ skipn (S k) ancs)) by lia.
  exists (cm * c * f b)%C, Hdim_new.
  split; [apply Cmult_neq_0; [apply Cmult_neq_0; [exact Hcm|exact Hc]|exact Hfb]|].
  intro g.
  assert (Hamp0 : forall gx, amp (qstate_dim qs) (qstate_vec qs) gx = (c * amp (qstate_dim qs0) (qstate_vec qs0) gx * prod_ancs (qstate_dim qs0) ancs gx)%C) by (intro gx; pose proof (Hamp gx) as Ht; rewrite amp_transport_state_vector in Ht; exact Ht); clear Hamp; rename Hamp0 into Hamp.
  rewrite amp_transport_state_vector.
  pose proof (Hamp' g) as H1; rewrite !amp_transport_state_vector in H1.
  rewrite H1, Hamp.
  rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (ins_bit (qstate_dim qs0 + k) b g) g)
    by (intros j Hj; apply ins_bit_lt; lia).
  rewrite (prod_ancs_ins_bit (qstate_dim qs0) ancs k (q, p, f) b g Hk); simpl.
  lca.
Qed.

Lemma ancs_ext_qamp : forall qs0 qs ancs k q p f f',
  ancs_qamp qs0 qs ancs ->
  nth_error ancs k = Some (q, p, f) ->
  (forall b, f b = f' b) ->
  ancs_qamp qs0 qs (firstn k ancs ++ (q, p, f') :: skipn (S k) ancs).
Proof.
  intros qs0 qs ancs k q p f f' [c [Hdim [Hc Hamp]]] Hk Hext.
  assert (Hk_lt : k < length ancs) by (apply nth_error_Some; congruence).
  assert (Hlen' : length (firstn k ancs ++ (q, p, f') :: skipn (S k) ancs) = length ancs).
  { rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn; lia. }
  assert (Hdim' : qstate_dim qs = qstate_dim qs0 + length (firstn k ancs ++ (q, p, f') :: skipn (S k) ancs)) by lia.
  exists c, Hdim'; split; [exact Hc|intro g].
  rewrite amp_transport_state_vector.
  assert (Hamp0 : forall gx, amp (qstate_dim qs) (qstate_vec qs) gx = (c * amp (qstate_dim qs0) (qstate_vec qs0) gx * prod_ancs (qstate_dim qs0) ancs gx)%C) by (intro gx; pose proof (Hamp gx) as Ht; rewrite amp_transport_state_vector in Ht; exact Ht); clear Hamp; rename Hamp0 into Hamp.
  rewrite Hamp; f_equal.
  assert (Hsplit : ancs = firstn k ancs ++ (q, p, f) :: skipn (S k) ancs).
  { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
  rewrite Hsplit at 1; rewrite !prod_ancs_app; simpl; rewrite Hext; reflexivity.
Qed.

Lemma eval_u1_fn_app : forall l1 l2 f b,
  eval_u1_fn (l1 ++ l2) f b = eval_u1_fn l2 (eval_u1_fn l1 f) b.
Proof.
  induction l1 as [|o tl IH]; intros; simpl; auto.
Qed.

(** ** 3. Bit Commitment Protocol Stages and Environment Invariant *)

Definition alice_ops (x x' : bool) : list u1_op :=
  (if x' then OpH :: OpS :: OpS :: OpH :: nil else nil) ++
  (if x then OpH :: nil else nil).

Definition alice_fn (x x' : bool) : bool -> Complex.C :=
  eval_u1_fn (alice_ops x x') ket0_fn.

Lemma bc_correct_outcome : forall x x' z,
  apply_u1_fn OpH (alice_fn x x') z <> Complex.C0 -> x = true -> z = x'.
Proof.
  intros x x' z Hne ->.
  destruct x', z; simpl in *; unfold alice_fn, alice_ops, ket0_fn in Hne; simpl in Hne; try reflexivity.
  - exfalso; apply Hne.
    change (eval_u1_fn ((OpH :: OpS :: OpS :: OpH :: nil) ++ (OpH :: OpH :: nil)) ket0_fn false = Complex.C0).
    rewrite eval_u1_fn_app, eval_u1_I, eval_u1_X; simpl; lca.
  - exfalso; apply Hne.
    change (eval_u1_fn (OpH :: OpH :: nil) ket0_fn true = Complex.C0).
    rewrite eval_u1_I; reflexivity.
Qed.

Lemma bc_correct_outcome_false : forall x x' z,
  alice_fn x x' z <> Complex.C0 -> x = false -> z = x'.
Proof.
  intros x x' z Hne ->.
  destruct x', z; simpl in *; unfold alice_fn, alice_ops, ket0_fn in Hne; simpl in Hne; try reflexivity.
  - exfalso; apply Hne; change (eval_u1_fn (OpH :: OpS :: OpS :: OpH :: nil) ket0_fn false = Complex.C0);
      rewrite eval_u1_X; simpl; lca.
  - exfalso; apply Hne; reflexivity.
Qed.

Definition rnd_H_fn : bool -> Complex.C := apply_u1_fn OpH ket0_fn.

Inductive R_stage :=
| R_idle (rem : nat)
| R_H (rem : nat) (qr : qubit_reference)
| R_meas (rem : nat) (qr : qubit_reference)
| R_send (rem : nat) (y : bool).

Inductive A_stage :=
| A_idle (rem : list bool)
| A_u1 (rem : list bool) (qa : qubit_reference) (x' : bool) (done ops : list u1_op)
| A_send (rem : list bool) (qa : qubit_reference)
| A_stop
| A_recv_g
| A_send_x
| A_send_ys (rem_ys : list bool)
| A_done.

Inductive B_stage :=
| B_recv_y (rem : nat)
| B_recv_x (rem : nat) (y : bool)
| B_if (rem : nat) (y : bool) (qa : qubit_reference)
| B_H (rem : nat) (y : bool) (qa : qubit_reference)
| B_meas (rem : nat) (y : bool) (qa : qubit_reference)
| B_recv_stop
| B_send_g
| B_recv_xbit
| B_recv_ys (rem_ys : nat)
| B_verify
| B_send_res (ok : bool)
| B_done.

Inductive E_stage :=
| E_wait
| E_done.

Definition proc_R (st : R_stage) : process :=
  match st with
  | R_idle rem => BC.P_R rem
  | R_H rem qr => H (Val (QVal qr)) (p_measure (Val (QVal qr)) (Bob .+ BC.lb <. (Var 0) .>; (BC.P_R rem)))
  | R_meas rem qr => p_measure (Val (QVal qr)) (Bob .+ BC.lb <. (Var 0) .>; (BC.P_R rem))
  | R_send rem y => Bob .+ BC.lb <. (Val (Primitives.Bool y)) .>; (BC.P_R rem)
  end.

Definition proc_A (x : bool) (ys : list bool) (st : A_stage) : process :=
  match st with
  | A_idle rem => BC.P_A_rec x rem ys
  | A_u1 rem qa _ _ ops => run_u1 ops qa (Bob .+ BC.data <. (Val (QVal qa)) .>; (BC.P_A_rec x rem ys))
  | A_send rem qa => Bob .+ BC.data <. (Val (QVal qa)) .>; (BC.P_A_rec x rem ys)
  | A_stop => BC.P_A_rec x nil ys
  | A_recv_g => Bob .& BC.lb .; (Bob .+ BC.lb <. (Val (Primitives.Bool x)) .>;
      (BC.send_all Bob (map (fun b => Val (Primitives.Bool b)) ys) (p_end nil)))
  | A_send_x => Bob .+ BC.lb <. (Val (Primitives.Bool x)) .>;
      (BC.send_all Bob (map (fun b => Val (Primitives.Bool b)) ys) (p_end nil))
  | A_send_ys rem_ys => BC.send_all Bob (map (fun b => Val (Primitives.Bool b)) rem_ys) (p_end nil)
  | A_done => p_end nil
  end.

Definition proc_B (m : nat) (g : bool) (env : list value) (st : B_stage) : process :=
  match st with
  | B_recv_y rem => subst_env_proc env 0 (BC.P_B_data rem m g)
  | B_recv_x rem _ => subst_env_proc env 0
      (Alice .& BC.data .; (let next := p_measure (Var 0) (BC.P_B_data rem m g) in
        IF ((Var 1) .=. (Val (Primitives.Bool true))) THEN H (Var 0) next ELSE next))
  | B_if rem _ _ => subst_env_proc env 0
      (let next := p_measure (Var 0) (BC.P_B_data rem m g) in
        IF ((Var 1) .=. (Val (Primitives.Bool true))) THEN H (Var 0) next ELSE next)
  | B_H rem _ _ => subst_env_proc env 0
      (H (Var 0) (p_measure (Var 0) (BC.P_B_data rem m g)))
  | B_meas rem _ _ => subst_env_proc env 0
      (p_measure (Var 0) (BC.P_B_data rem m g))
  | B_recv_stop => subst_env_proc env 0 (BC.P_B_data 0 m g)
  | B_send_g => subst_env_proc env 0
      (Alice .+ BC.lb <. (Val (Primitives.Bool g)) .>;
        (Alice .& BC.lb .; (BC.receive_all Alice m (BC.P_B_v m))))
  | B_recv_xbit => subst_env_proc env 0
      (Alice .& BC.lb .; (BC.receive_all Alice m (BC.P_B_v m)))
  | B_recv_ys rem_ys => subst_env_proc env 0
      (BC.receive_all Alice rem_ys (BC.P_B_v m))
  | B_verify => subst_env_proc env 0 (BC.P_B_v m)
  | B_send_res ok =>
      Env .+ (if ok then BC.verified else BC.notVerified) <. UNIT .>; (p_end nil)
  | B_done => p_end nil
  end.

Definition proc_E (st : E_stage) : process :=
  match st with
  | E_wait => BC.P_E
  | E_done => p_end nil
  end.

Lemma proc_R_nonrec : forall st R, proc_R st <> p_rec R.
Proof. intros [| | |]; simpl; try discriminate; destruct rem; simpl; discriminate. Qed.
Lemma proc_A_nonrec : forall x ys st R, proc_A x ys st <> p_rec R.
Proof.
  intros x ys [rem|rem qa x' done ops| | | | |rem_ys|]; simpl; try discriminate.
  - destruct rem; simpl; discriminate.
  - destruct ops as [|[]]; simpl; discriminate.
  - destruct rem_ys; simpl; discriminate.
Qed.
Lemma proc_B_nonrec : forall m g env st R, proc_B m g env st <> p_rec R.
Proof.
  intros m g env [rem| | | | | | | |rem_ys| | |]; simpl; try discriminate.
  - destruct rem; simpl; discriminate.
  - destruct rem_ys; simpl; discriminate.
Qed.
Lemma proc_E_nonrec : forall st R, proc_E st <> p_rec R.
Proof. intros []; simpl; discriminate. Qed.

(** Bob's classical environment after [k] completed rounds (for [k <= m]). *)
Definition bc_rounds_env_ok (x : bool) (xs : list bool) (k : nat) (env : list value) : Prop :=
  length env = 3 * k /\
  forall j, j < k ->
    exists (z y : bool) (qa : qubit_reference),
      nth_error env (3 * j) = Some (Primitives.Bool z) /\
      nth_error env (3 * j + 1) = Some (QVal qa) /\
      nth_error env (3 * j + 2) = Some (Primitives.Bool y) /\
      (y = x -> z = nth (k - 1 - j) xs false).

Lemma eval_verification_expression_true : forall x xs env_r,
  bc_rounds_env_ok x xs (length xs) env_r ->
  let env := rev (map (fun b => Primitives.Bool b) xs) ++
             Primitives.Bool x :: Primitives.Bool false :: env_r in
  evaluate_expression (subst_env env 0 (BC.verification_expression (length xs) (length xs))) =
    Some (Primitives.Bool true).
Proof.
  intros x xs env_r [Hlen Hrounds] env.
  set (m := length xs).
  assert (Hcheck : forall n, n <= m ->
    evaluate_expression (subst_env env 0 (BC.verification_expression m n)) =
      Some (Primitives.Bool true)).
  { induction n as [|j IH]; intro Hle; [reflexivity|].
    simpl BC.verification_expression.
    rewrite subst_env_op; cbn [map].
    unfold BC.check_pair.
    repeat (rewrite subst_env_op; cbn [map]).
    assert (Hj : j < m) by lia.
    destruct (Hrounds j Hj) as [z [y [qa [Hz [_ [Hy Hcorr]]]]]].
    assert (Henv_j : nth_error env j = Some (Primitives.Bool (nth (m - 1 - j) xs false))).
    { unfold env; rewrite nth_error_app1 by (rewrite length_rev, length_map; exact Hj).
      rewrite nth_error_rev by (rewrite length_map; exact Hj).
      rewrite length_map.
      replace (m - S j) with (m - 1 - j) by lia.
      rewrite nth_error_map.
      rewrite (nth_error_nth' xs false) by lia.
      rewrite (proj2 (Nat.ltb_lt j (length xs)) Hj); cbn [option_map].
      f_equal; f_equal; f_equal; lia. }
    assert (Henv_m : nth_error env m = Some (Primitives.Bool x)).
    { unfold env; rewrite nth_error_app2 by (rewrite length_rev, length_map; lia).
      rewrite length_rev, length_map, Nat.sub_diag; reflexivity. }
    assert (Henv_z : nth_error env (m + 2 + 3 * j) = Some (Primitives.Bool z)).
    { unfold env; rewrite nth_error_app2 by (rewrite length_rev, length_map; lia).
      rewrite length_rev, length_map; fold m.
      replace (m + 2 + 3 * j - m) with (S (S (3 * j))) by lia; simpl; exact Hz. }
    assert (Henv_y : nth_error env (m + 4 + 3 * j) = Some (Primitives.Bool y)).
    { unfold env; rewrite nth_error_app2 by (rewrite length_rev, length_map; lia).
      rewrite length_rev, length_map; fold m.
      replace (m + 4 + 3 * j - m) with (S (S (3 * j + 2))) by lia; simpl; exact Hy. }
    assert (Hhit0 : forall k v, nth_error env k = Some v -> subst_env env 0 (Var k) = Val v)
      by (intros k v Hv; exact (subst_env_var_hit env 0 k v Hv)).
    rewrite (Hhit0 (m + 4 + 3 * j) _ Henv_y).
    rewrite (Hhit0 m _ Henv_m).
    rewrite (Hhit0 (m + 2 + 3 * j) _ Henv_z).
    rewrite (Hhit0 j _ Henv_j).
    cbn [evaluate_expression map]; rewrite (IH ltac:(lia)); simpl.
    destruct (Bool.eqb y x) eqn:Eyx.
    - apply Bool.eqb_prop in Eyx; rewrite (Hcorr Eyx), Bool.eqb_reflx; reflexivity.
    - reflexivity. }
  exact (Hcheck m (Nat.le_refl m)).
Qed.

(** Wait: double-check the exact [subst_env] simplification in [eval_verification_expression_true] —
    cleanly proven via explicit [rewrite (subst_env_var_hit ...)] after [subst_env_op]. *)

Definition bc_inv (qs0 : quantum_state) (x : bool) (xs : list bool) (g : bool)
    (sent_verified : bool) (qs : quantum_state) (s : session) : Prop :=
  let m := length xs in
  exists (r_st : R_stage) (a_st : A_stage) (b_st : B_stage) (e_st : E_stage)
         (env : list value) (ancs : list anc_entry),
    s Rnd = Some (proc_R r_st) /\
    s Alice = Some (proc_A x xs a_st) /\
    s Bob = Some (proc_B m g env b_st) /\
    s Env = Some (proc_E e_st) /\
    (forall pt, pt <> Rnd -> pt <> Alice -> pt <> Bob -> pt <> Env -> s pt = None) /\
    ancs_map_ok qs0 qs ancs /\
    ancs_qamp qs0 qs ancs /\
    (* Exact coupling of Rnd, Alice, Bob, Env, env, and ancs *)
    (exists (k_done : nat) (k_r : nat) (k_a : nat)
            (env_r : list value)
            (r_anc : option qubit_reference)
            (a_anc : option (qubit_reference * bool * (bool -> Complex.C)))
            (b_anc : option (qubit_reference * bool * bool)),
       bc_rounds_env_ok x xs k_done env_r /\
       k_done <= m /\
       (* Round-counter coupling *)
       (match b_st with
        | B_recv_y rem => rem = m - k_done /\ k_done < m /\ env = env_r /\ b_anc = None /\ sent_verified = false /\ e_st = E_wait
        | B_recv_x rem y => rem = m - k_done - 1 /\ k_done < m /\ env = Primitives.Bool y :: env_r /\ b_anc = None /\ sent_verified = false /\ e_st = E_wait
        | B_if rem y qa => rem = m - k_done - 1 /\ k_done < m /\ env = QVal qa :: Primitives.Bool y :: env_r /\ b_anc = Some (qa, nth k_done xs false, false) /\ sent_verified = false /\ e_st = E_wait
        | B_H rem y qa => rem = m - k_done - 1 /\ k_done < m /\ y = true /\ env = QVal qa :: Primitives.Bool y :: env_r /\ b_anc = Some (qa, nth k_done xs false, false) /\ sent_verified = false /\ e_st = E_wait
        | B_meas rem y qa => rem = m - k_done - 1 /\ k_done < m /\ env = QVal qa :: Primitives.Bool y :: env_r /\ b_anc = Some (qa, nth k_done xs false, y) /\ sent_verified = false /\ e_st = E_wait
        | B_recv_stop => k_done = m /\ env = env_r /\ b_anc = None /\ sent_verified = false /\ e_st = E_wait
        | B_send_g => k_done = m /\ env = Primitives.Bool false :: env_r /\ b_anc = None /\ sent_verified = false /\ e_st = E_wait
        | B_recv_xbit => k_done = m /\ env = Primitives.Bool false :: env_r /\ b_anc = None /\ sent_verified = false /\ e_st = E_wait
        | B_recv_ys rem_ys => k_done = m /\ rem_ys <= m /\ b_anc = None /\ sent_verified = false /\ e_st = E_wait /\
            env = rev (map (fun b => Primitives.Bool b) (firstn (m - rem_ys) xs)) ++ Primitives.Bool x :: Primitives.Bool false :: env_r
        | B_verify => k_done = m /\ b_anc = None /\ sent_verified = false /\ e_st = E_wait /\
            env = rev (map (fun b => Primitives.Bool b) xs) ++ Primitives.Bool x :: Primitives.Bool false :: env_r
        | B_send_res ok => k_done = m /\ ok = true /\ b_anc = None /\ sent_verified = false /\ e_st = E_wait
        | B_done => k_done = m /\ b_anc = None /\ sent_verified = true /\ e_st = E_done
        end) /\
       (* Rnd state coupling *)
       (match r_st with
        | R_idle rem => rem = m - k_r /\ r_anc = None
        | R_H rem qr => rem = m - k_r - 1 /\ k_r < m /\ r_anc = Some qr
        | R_meas rem qr => rem = m - k_r - 1 /\ k_r < m /\ r_anc = Some qr
        | R_send rem _ => rem = m - k_r - 1 /\ k_r < m /\ r_anc = None
        end) /\
       (* Alice state coupling *)
       (match a_st with
        | A_idle rem => rem = skipn k_a xs /\ a_anc = None /\ (match b_st with B_recv_y _ | B_recv_x _ _ | B_if _ _ _ | B_H _ _ _ | B_meas _ _ _ | B_recv_stop => True | _ => False end)
        | A_u1 rem qa x' done ops => rem = skipn (S k_a) xs /\ k_a < m /\ x' = nth k_a xs false /\ done ++ ops = alice_ops x x' /\ a_anc = Some (qa, x', eval_u1_fn done ket0_fn) /\ ops <> nil
        | A_send rem qa => rem = skipn (S k_a) xs /\ k_a < m /\ a_anc = Some (qa, nth k_a xs false, alice_fn x (nth k_a xs false))
        | A_stop => k_a = m /\ a_anc = None /\ (match b_st with B_recv_y _ | B_recv_x _ _ | B_if _ _ _ | B_H _ _ _ | B_meas _ _ _ | B_recv_stop => True | _ => False end)
        | A_recv_g => k_a = m /\ a_anc = None /\ (match b_st with B_send_g => True | _ => False end)
        | A_send_x => k_a = m /\ a_anc = None /\ (match b_st with B_recv_xbit => True | _ => False end)
        | A_send_ys rem_ys => k_a = m /\ a_anc = None /\
            (match b_st with B_recv_ys r_ys => rem_ys = skipn (m - r_ys) xs | B_verify | B_send_res _ | B_done => rem_ys = nil | _ => False end)
        | A_done => k_a = m /\ a_anc = None /\
            (match b_st with B_verify | B_send_res _ | B_done => True | _ => False end)
        end) /\
       (* Sync bounds on k_r and k_a relative to k_done and Bob stage *)
       (match b_st with
        | B_recv_y _ => k_r = k_done /\ k_a = k_done
        | B_recv_x _ _ => k_r = k_done + 1 /\ k_a = k_done
        | B_if _ _ _ | B_H _ _ _ | B_meas _ _ _ => k_r = k_done + 1 /\ k_a = k_done + 1
        | _ => k_r = m /\ k_a = m
        end) /\
       (* Exact multiset (length + membership) of live ancillas *)
       (let r_list := match r_st, r_anc with
                      | R_H _ _, Some qr => (qr, Rnd, ket0_fn) :: nil
                      | R_meas _ _, Some qr => (qr, Rnd, rnd_H_fn) :: nil
                      | _, _ => nil
                      end in
        let a_list := match a_anc with
                      | Some (qa, _, fa) => (qa, Alice, fa) :: nil
                      | None => nil
                      end in
        let b_list := match b_anc with
                      | Some (qb, x', applied_H) =>
                          (qb, Bob, if applied_H then apply_u1_fn OpH (alice_fn x x') else alice_fn x x') :: nil
                      | None => nil
                      end in
        length ancs = length r_list + length a_list + length b_list /\
        (forall e, In e r_list -> In e ancs) /\
        (forall e, In e a_list -> In e ancs) /\
        (forall e, In e b_list -> In e ancs) /\
        (forall e, In e ancs -> In e r_list \/ In e a_list \/ In e b_list)) /\
       (* Disjointness between live Rnd / Alice / Bob ancillas is already forced by NoDup in ancs_map_ok;
          additionally assert no duplicate across r_list/a_list/b_list when checking lengths *)
       (match r_anc, a_anc with Some qr, Some (qa, _, _) => qr <> qa | _, _ => True end) /\
       (match r_anc, b_anc with Some qr, Some (qb, _, _) => qr <> qb | _, _ => True end) /\
       (match a_anc, b_anc with Some (qa, _, _), Some (qb, _, _) => qa <> qb | _, _ => True end)).

(** Wait: notice in [bc_inv] that for [B_recv_stop], [Alice] could be at [A_stop] or [A_idle nil] (same process!),
    and when [A_send_ys nil] occurs, [A_send_ys nil] IS [p_end nil] = [A_done].
    Keeping [match a_st] synced with [k_r = m /\ k_a = m] works cleanly: in [B_recv_stop], Alice is at
    [A_idle nil] or [A_stop]; in [B_recv_ys 0], Bob is at [B_verify]; in [B_send_ys nil], Alice is at [A_done]. *)

(** ** 4. Helper: Stepping a Single [u1_op] in [ancs] and Checking Postcondition *)

Lemma bc_inv_post : forall qs0 x xs g sent_verified qs s,
  bc_inv qs0 x xs g sent_verified qs s ->
  finished s ->
  (sent_verified = false -> False) /\
  exists (Hdim : qstate_dim qs = qstate_dim qs0),
    equivalent (qstate_map qs) (qstate_map qs0) /\
    @ray_equiv (2 ^ qstate_dim qs0) 1
      (transport_state_vector Hdim (qstate_vec qs))
      (qstate_vec qs0).
Proof.
  intros qs0 x xs g sent_verified qs s
    [r_st [a_st [b_st [e_st [env [ancs [HR [HA [HB [HE [Hnone [Hok [Hqamp Hcoup]]]]]]]]]]]]] Hfin.
  destruct Hcoup as [k_done [k_r [k_a [env_r [r_anc [a_anc [b_anc
    [Henv [Hk_le [Hb_c [Hr_c [Ha_c [Hsync [Hanc_eq _]]]]]]]]]]]]]].
  assert (Hend_R : exists lz, proc_R r_st = p_end lz)
    by (destruct (Hfin Rnd _ HR) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_R_nonrec r_st)))).
  assert (Hend_A : exists lz, proc_A x xs a_st = p_end lz)
    by (destruct (Hfin Alice _ HA) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_A_nonrec x xs a_st)))).
  assert (Hend_B : exists lz, proc_B (length xs) g env b_st = p_end lz)
    by (destruct (Hfin Bob _ HB) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_B_nonrec _ _ _ b_st)))).
  assert (Hend_E : exists lz, proc_E e_st = p_end lz)
    by (destruct (Hfin Env _ HE) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_E_nonrec e_st)))).
  destruct b_st; try (destruct Hend_B as [? ?]; simpl in *; try discriminate;
    first [destruct rem; simpl in *; discriminate | destruct rem_ys; simpl in *; discriminate]).
  destruct Hb_c as [-> [-> [-> ->]]].
  destruct Hsync as [-> ->].
  destruct r_st; try (destruct Hend_R as [? ?]; simpl in *; discriminate).
  destruct Hr_c as [Hrem_r ->].
  assert (Ha_none : a_anc = None).
  { destruct a_st; try (destruct Hend_A as [? ?]; simpl in *; try discriminate;
      first [destruct rem; simpl in *; discriminate | destruct ops as [|[]]; simpl in *; discriminate | destruct rem_ys; simpl in *; discriminate]);
    try exact (proj1 (proj2 Ha_c)); try exact (proj2 Ha_c); try exact (proj1 Ha_c). }
  destruct Hanc_eq as [Hlen_anc _]; subst a_anc; simpl in Hlen_anc.
  destruct ancs; [|simpl in Hlen_anc; lia].
  destruct Hok as [Hdim [_ [Hspec [_ Hnone_m]]]].
  destruct Hqamp as [c [Hdim' [Hc Hamp]]].
  split; [discriminate|].
  assert (Hdim0 : qstate_dim qs = qstate_dim qs0) by (simpl in Hdim; lia).
  exists Hdim0; split.
  - apply quantum_map_eq_of_pointwise; intro r.
    destruct (qstate_map qs0 r) as [[ow idx]|] eqn:Er0.
    + exact (Hspec r ow idx Er0).
    + exact (Hnone_m r Er0 ltac:(simpl; tauto)).
  - apply ray_equiv_of_amp with (c := c).
    + apply WF_transport_state_vector; exact (proj1 (proj2_sig (projT2 qs))).
    + exact (proj1 (proj2_sig (projT2 qs0))).
    + exact Hc.
    + intro g0; rewrite amp_transport_state_vector.
      pose proof (Hamp g0) as H1; rewrite amp_transport_state_vector in H1.
      simpl in H1; rewrite H1; lca.
Qed.

(** ** 5. Note on Main Theorem Structure *)
(** To keep the [step] inversion clean across all interleavings, we prove a
    self-contained [bc_inv_step] by induction on [actions]. Every case dispatches
    by the active participant ([Rnd], [Alice], [Bob], [Env]) and updates only
    that participant's stage and (if quantum) [ancs] via the 4 reusable lemmas
    [ancs_newq_*], [ancs_transfer_qamp], [ancs_u1_qamp], [ancs_meas_*]. *)

Lemma bc_inv_step : forall qs0 x xs g actions end_state pi,
  forall sent_verified qs s,
    bc_inv qs0 x xs g sent_verified qs s ->
    multistep (qs, s) actions end_state pi ->
    finished (snd end_state) ->
    (sent_verified = false ->
       In (Transmit Bob Env BC.verified (Primitives.Bool false)) actions) /\
    ~ In (Transmit Bob Env BC.notVerified (Primitives.Bool false)) actions /\
    exists (Hdim : qstate_dim (fst end_state) = qstate_dim qs0),
      equivalent (qstate_map (fst end_state)) (qstate_map qs0) /\
      @ray_equiv (2 ^ qstate_dim qs0) 1
        (transport_state_vector Hdim (qstate_vec (fst end_state)))
        (qstate_vec qs0).
Proof.
  intros qs0 x xs g actions end_state pi.
  revert pi; induction actions as [|a la IH]; intros pi sent_verified qs s Hinv Hms Hfin.
  - inversion Hms as [? ? s' Heq|]; subst.
    assert (Hinv' : bc_inv qs0 x xs g sent_verified qs s').
    { destruct Hinv as [r_st [a_st [b_st [e_st [env [ancs [HR [HA [HB [HE [Hnone Hrest]]]]]]]]]]].
      exists r_st, a_st, b_st, e_st, env, ancs.
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HR|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HA|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HB|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HE|].
      split; [intros pt H1 H2 H3 H4; rewrite (equivalent_lookup _ _ _ Heq); exact (Hnone pt H1 H2 H3 H4)|].
      exact Hrest. }
    destruct (bc_inv_post qs0 x xs g sent_verified qs s' Hinv' Hfin) as [Hsv Hpost].
    split; [intro H; exfalso; exact (Hsv H)|split; [simpl; tauto|exact Hpost]].
  - inversion Hms as [|? [qs' s'] ? r1 r2 ? ? Hstep Htail]; subst.
    assert (Hnr : forall pt P, s pt = Some P -> forall R, P <> p_rec R).
    { destruct Hinv as [r_st [a_st [b_st [e_st [env [ancs [HR [HA [HB [HE [Hnone _]]]]]]]]]]].
      intros pt P Hp.
      destruct (participant_dec pt Rnd) as [->|H1]; [rewrite HR in Hp; inversion Hp; subst; apply proc_R_nonrec|].
      destruct (participant_dec pt Alice) as [->|H2]; [rewrite HA in Hp; inversion Hp; subst; apply proc_A_nonrec|].
      destruct (participant_dec pt Bob) as [->|H3]; [rewrite HB in Hp; inversion Hp; subst; apply proc_B_nonrec|].
      destruct (participant_dec pt Env) as [->|H4]; [rewrite HE in Hp; inversion Hp; subst; apply proc_E_nonrec|].
      rewrite Hnone in Hp by assumption; discriminate. }
    assert (Hpres := step_participants_present qs s a qs' s' r1 Hstep).
    destruct Hinv as [r_st [a_st [b_st [e_st [env [ancs [HR [HA [HB [HE [Hnone [Hok [Hqamp Hcoup]]]]]]]]]]]]].
    assert (Hact : match a with
                   | Tau pt => pt = Rnd \/ pt = Alice \/ pt = Bob \/ pt = Env
                   | Transmit p1 p2 _ _ =>
                       (p1 = Rnd \/ p1 = Alice \/ p1 = Bob \/ p1 = Env) /\
                       (p2 = Rnd \/ p2 = Alice \/ p2 = Bob \/ p2 = Env)
                   end).
    { destruct a as [pt|p1 p2 l v]; simpl in Hpres.
      - destruct (participant_dec pt Rnd); auto; destruct (participant_dec pt Alice); auto;
        destruct (participant_dec pt Bob); auto; destruct (participant_dec pt Env); auto;
        exfalso; apply Hpres; exact (Hnone pt n n0 n1 n2).
      - destruct Hpres as [H1 H2]; split;
        [destruct (participant_dec p1 Rnd); auto; destruct (participant_dec p1 Alice); auto;
         destruct (participant_dec p1 Bob); auto; destruct (participant_dec p1 Env); auto;
         exfalso; apply H1; exact (Hnone p1 n n0 n1 n2)
        |destruct (participant_dec p2 Rnd); auto; destruct (participant_dec p2 Alice); auto;
         destruct (participant_dec p2 Bob); auto; destruct (participant_dec p2 Env); auto;
         exfalso; apply H2; exact (Hnone p2 n n0 n1 n2)]. }
    Ltac bc_bad_tau :=
      unfold BC.P_R, BC.P_A, BC.P_B, BC.P_E, BC.P_A_rec, BC.P_B_data, BC.P_B_v in *; simpl in *;
      match goal with
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_end _) |- _ =>
          exfalso; exact (step_end_inv _ _ _ _ _ _ _ Hp H)
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_send _ _ _ _) |- _ =>
          exfalso; exact (step_send_tau_inv _ _ _ _ _ _ _ _ _ _ Hp H)
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_recv _ _) |- _ =>
          exfalso; exact (step_recv_tau_inv _ _ _ _ _ _ _ _ Hp H)
      end.
    Ltac bc_bad_tx Hnr :=
      unfold BC.P_R, BC.P_A, BC.P_B, BC.P_E, BC.P_A_rec, BC.P_B_data, BC.P_B_v in *; simpl in *;
      match goal with
      | H : step (_, _) (Transmit ?p ?p _ _) _ _, H1 : ?s ?p = Some ?P1 |- _ =>
          destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P1 H H1 H1 (Hnr _ _ H1) (Hnr _ _ H1))
            as [? [? [? [? ?]]]]; discriminate
      | H : step (_, _) (Transmit ?p1 ?p2 _ _) _ _,
        H1 : ?s ?p1 = Some (p_send ?p2 ?ls (Val (QVal ?q0)) _),
        H2 : ?s ?p2 = Some (p_recv ?p1 _) |- _ =>
          destruct (step_comm_Q_val _ _ p1 p2 _ ls _ q0 _ _ _ _ _ H1 H2 H)
            as [? [? [? [? [-> [-> [_ [? [Hnth _]]]]]]]]]; unfold BC.stop, BC.data, BC.lb, BC.verified, BC.notVerified in Hnth; simpl in Hnth; discriminate
      | H : step (_, _) (Transmit ?p1 ?p2 _ _) _ _,
        H1 : ?s ?p1 = Some (p_send ?p2 ?ls (Val ?vs) _),
        H2 : ?s ?p2 = Some (p_recv ?p1 _) |- _ =>
          destruct (step_comm_C_val _ _ p1 p2 _ ls _ vs _ _ _ _ _
            ltac:(intros ? Heq; discriminate) H1 H2 H)
            as [? [-> [-> [_ [Hnth _]]]]]; unfold BC.stop, BC.data, BC.lb, BC.verified, BC.notVerified in Hnth; simpl in Hnth; discriminate
      | H : step (_, _) (Transmit ?p1 ?p2 _ _) _ _, H1 : ?s ?p1 = Some ?P1, H2 : ?s ?p2 = Some ?P2 |- _ =>
          destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P2 H H1 H2 (Hnr _ _ H1) (Hnr _ _ H2))
            as [? [? [? [? ?]]]]; discriminate
      end.
    Ltac bc_none Hstep Hnone :=
      intros pt Hn1 Hn2 Hn3 Hn4;
      match type of Hstep with
      | step (_, _) (Tau _) _ _ => eapply step_other_none_tau; [exact Hstep|exact (Hnone pt Hn1 Hn2 Hn3 Hn4)]
      | step (_, _) (Transmit _ _ _ _) _ _ => eapply step_other_none_tx; [exact Hstep|exact (Hnone pt Hn1 Hn2 Hn3 Hn4)]
      end.
    Ltac bc_nonrec_goal :=
      intro R;
      repeat match goal with
      | |- subst_env_proc _ _ (BC.P_B_data ?n _ _) <> _ => match n with 0 => fail 1 | S _ => fail 1 | _ => destruct n end
      | |- subst_env_proc _ _ (BC.receive_all _ ?n _) <> _ => match n with 0 => fail 1 | S _ => fail 1 | _ => destruct n end
      | |- BC.P_R ?n <> _ => match n with 0 => fail 1 | S _ => fail 1 | _ => destruct n end
      | |- BC.P_A_rec _ ?l _ <> _ => match l with nil => fail 1 | _ :: _ => fail 1 | _ => destruct l end
      | |- BC.send_all _ (map _ ?l) _ <> _ => match l with nil => fail 1 | _ :: _ => fail 1 | _ => destruct l end
      | |- run_u1 ?ops _ _ <> _ => is_var ops; destruct ops as [|[]]
      | |- run_u1 (?o :: _) _ _ <> _ => is_var o; destruct o
      end;
      unfold BC.P_B_v; simpl; try discriminate;
      try (apply proc_R_nonrec || apply proc_A_nonrec || apply proc_B_nonrec || apply proc_E_nonrec).
    Ltac bc_unf_one Hunf Hnr :=
      rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr);
      [repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption |
       bc_nonrec_goal].
    Ltac bc_split_inv := split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    Ltac bc_solve_sub :=
      try solve [assumption | reflexivity | lia
                | (simpl; repeat (match goal with
                                  | |- context [?x] => is_var x; match type of x with option _ => destruct x; simpl end
                                  | |- match ?p with pair _ _ => _ end => destruct p; simpl
                                  end); exact Logic.I)
                | repeat split; try assumption; try reflexivity; try lia].
    Ltac bc_split_coup :=
      split; [bc_solve_sub|
      split; [bc_solve_sub|
      split; [bc_solve_sub|
      split; [bc_solve_sub|
      split; [bc_solve_sub|
      split; [bc_solve_sub|
      split; [bc_solve_sub|
      split; [bc_solve_sub|
      split; [bc_solve_sub|
              bc_solve_sub]]]]]]]]].
    Ltac bc_unf_two p1 p2 Hunf Hnr :=
      rewrite (unfoldM_nonrec_eq _ _ Hunf ltac:(intros pt0 P0 Hp0;
        destruct (participant_dec pt0 p1); [subst; rewrite insert_eq in Hp0; inversion Hp0; subst P0; bc_nonrec_goal |
        rewrite insert_neq in Hp0 by congruence;
        destruct (participant_dec pt0 p2); [subst; rewrite insert_eq in Hp0; inversion Hp0; subst P0; bc_nonrec_goal |
        rewrite insert_neq in Hp0 by congruence; exact (Hnr _ _ Hp0)]]));
      repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption.
    destruct Hcoup as [k_done [k_r [k_a [env_r [r_anc [a_anc [b_anc
      [Henv [Hk_le [Hb_c [Hr_c [Ha_c [Hsync [Hanc_eq [Hdisj_ra [Hdisj_rb Hdisj_ab]]]]]]]]]]]]]]]].
    (* Helper to propagate the result across non-Bob->Env steps *)
    assert (Hno_bad_if_not_be :
      (forall p1 p2 l v, a = Transmit p1 p2 l v -> p1 = Bob -> p2 = Env -> False) ->
      (forall (sv' : bool), sv' = sent_verified ->
        (sv' = false -> In (Transmit Bob Env BC.verified (Primitives.Bool false)) la) /\
        ~ In (Transmit Bob Env BC.notVerified (Primitives.Bool false)) la /\
        exists (Hdim : qstate_dim (fst end_state) = qstate_dim qs0), equivalent (qstate_map (fst end_state)) (qstate_map qs0) /\
          @ray_equiv (2 ^ qstate_dim qs0) 1 (transport_state_vector Hdim (qstate_vec (fst end_state))) (qstate_vec qs0)) ->
      (sent_verified = false -> In (Transmit Bob Env BC.verified (Primitives.Bool false)) (a :: la)) /\
      ~ In (Transmit Bob Env BC.notVerified (Primitives.Bool false)) (a :: la) /\
      exists (Hdim : qstate_dim (fst end_state) = qstate_dim qs0), equivalent (qstate_map (fst end_state)) (qstate_map qs0) /\
        @ray_equiv (2 ^ qstate_dim qs0) 1 (transport_state_vector Hdim (qstate_vec (fst end_state))) (qstate_vec qs0)).
    { intros Hnbe Hres; specialize (Hres sent_verified eq_refl); destruct Hres as [Hin [Hni Hex]].
      split; [intro Hsv; right; exact (Hin Hsv)|split; [intro Hc; destruct Hc as [Heq|Htl]; [exact (Hnbe _ _ _ _ Heq eq_refl eq_refl)|exact (Hni Htl)]|exact Hex]]. }
    destruct a as [pt|p1 p2 l v].
    - (* Tau step: pt in {Rnd, Alice, Bob, Env} *)
      destruct Hact as [->|[->|[->| ->]]].
      + (* Tau Rnd *)
        apply Hno_bad_if_not_be; [discriminate|intros sv' ->].
        destruct r_st as [rem|rem qr|rem qr|rem y]; simpl in HR; try bc_bad_tau.
        * (* R_idle rem: newq *)
          destruct rem as [|rem']; simpl in HR; [bc_bad_tau|].
          destruct Hr_c as [Hrem_r Hr_none]; subst r_anc.
          assert (Hkr_lt : k_r < length xs) by lia.
          destruct (step_newq_amp qs s Rnd _ qs' s' r1 HR Hstep)
            as [qr [Hfresh [Hdim1 [Hqr1 [Hneq1 [Hamp1 [Hunf _]]]]]]].
          simpl in Hunf; rewrite subst_expr_P_R_at in Hunf.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (R_H rem' qr), a_st, b_st, e_st, env, (ancs ++ (qr, Rnd, ket0_fn) :: nil); bc_split_inv.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- bc_none Hstep Hnone.
          -- exact (ancs_newq_ok qs0 qs qs' ancs Rnd qr Hok Hfresh Hdim1 Hqr1 Hneq1).
          -- exact (ancs_newq_qamp qs0 qs qs' ancs Rnd qr Hdim1 Hqamp Hamp1).
          -- exists k_done, k_r, k_a, env_r, (Some qr), a_anc, b_anc; bc_split_coup.
             ++ destruct Hanc_eq as [Hl [H1 [H2 [H3 H4]]]]; simpl in Hl |- *; repeat split.
                ** rewrite length_app; simpl; lia.
                ** intros e [<-|[]]; apply in_or_app; right; left; reflexivity.
                ** intros e He; apply in_or_app; left; exact (H2 e He).
                ** intros e He; apply in_or_app; left; exact (H3 e He).
                ** intros e He; apply in_app_or in He as [He|[<-|[]]];
                     [destruct (H4 e He) as [[]|[?|?]]; auto|left; left; reflexivity].
             ++ destruct a_anc as [[[qa ?] ?]|]; [|trivial].
                intro Heq; subst qa; apply Hfresh.
                destruct Hanc_eq as [_ [_ [H2 _]]].
                destruct (ancs_lookup_idx qs0 qs ancs qr Alice _ Hok (H2 _ (or_introl eq_refl))) as [k [_ [_ Hlk]]].
                apply in_map_iff; exists (qr, (Alice, qstate_dim qs0 + k)); split; [reflexivity|].
                apply (proj2 (proj2 (specs _ _ _) qr _)); exact Hlk.
             ++ destruct b_anc as [[[qb ?] ?]|]; [|trivial].
                intro Heq; subst qb; apply Hfresh.
                destruct Hanc_eq as [_ [_ [_ [H3 _]]]].
                destruct (ancs_lookup_idx qs0 qs ancs qr Bob _ Hok (H3 _ (or_introl eq_refl))) as [k [_ [_ Hlk]]].
                apply in_map_iff; exists (qr, (Bob, qstate_dim qs0 + k)); split; [reflexivity|].
                apply (proj2 (proj2 (specs _ _ _) qr _)); exact Hlk.
        * (* R_H rem qr: H qr *)
          destruct Hr_c as [Hrem_r [Hkr_lt ->]].
          destruct Hanc_eq as [Hl [H1 [H2 [H3 H4]]]].
          destruct (ancs_lookup_idx qs0 qs ancs qr Rnd ket0_fn Hok (H1 _ (or_introl eq_refl)))
            as [k [Hk [_ Hqr_lk]]].
          destruct (step_unitary_1_amp qs s Rnd UH qr _ qs' s' r1 Rnd (qstate_dim qs0 + k) HR Hqr_lk Hstep)
            as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
          set (ancs' := firstn k ancs ++ (qr, Rnd, rnd_H_fn) :: skipn (S k) ancs).
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (R_meas rem qr), a_st, b_st, e_st, env, ancs'; bc_split_inv.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- bc_none Hstep Hnone.
          -- exact (ancs_update_nth_ok qs0 qs qs' ancs k qr Rnd Rnd ket0_fn rnd_H_fn Hok Hk Hdim1 (eq_trans (f_equal (fun mp : finite_map qubit_reference (participant * nat) => mp qr) Hmap1) Hqr_lk) (fun r _ => f_equal (fun mp : finite_map qubit_reference (participant * nat) => mp r) Hmap1)).
          -- exact (ancs_u1_qamp qs0 qs qs' ancs k qr Rnd ket0_fn OpH Hdim1 Hqamp Hk Hamp1).
          -- exists k_done, k_r, k_a, env_r, (Some qr), a_anc, b_anc; bc_split_coup; try (match goal with |- let _ := _ in _ => simpl; split; [|split; [|split; [|split]]] end).
             ++ simpl in Hl |- *; unfold ancs'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn;
                  assert (k < length ancs) by (apply nth_error_Some; congruence); replace (Nat.min k (length ancs) + S (length ancs - S k)) with (length ancs) by lia; exact Hl.
             ++ intros e [<-|[]]; unfold ancs'; apply in_or_app; right; left; reflexivity.
             ++ intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qr, Rnd, ket0_fn) :: skipn (S k) ancs).
                { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                specialize (H2 e He); rewrite Hsplit in H2; apply in_app_or in H2 as [Ha|[Heq|Hb]].
                ** unfold ancs'; apply in_or_app; left; exact Ha.
                ** destruct a_anc as [[[qa ?] ?]|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                ** unfold ancs'; apply in_or_app; right; right; exact Hb.
             ++ intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qr, Rnd, ket0_fn) :: skipn (S k) ancs).
                { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                specialize (H3 e He); rewrite Hsplit in H3; apply in_app_or in H3 as [Ha|[Heq|Hb]].
                ** unfold ancs'; apply in_or_app; left; exact Ha.
                ** destruct b_anc as [[[qb ?] ?]|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                ** unfold ancs'; apply in_or_app; right; right; exact Hb.
             ++ intros e He; unfold ancs' in He; apply in_app_or in He as [Ha|[<-|Hb]].
                ** assert (Hsplit : ancs = firstn k ancs ++ (qr, Rnd, ket0_fn) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   destruct (H4 e (eq_ind_r (In e) (in_or_app _ _ _ (or_introl Ha)) Hsplit)) as [[Heq|[]]|Hr]; [subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qr (map (fun '(q0, _, _) => q0) (firstn k ancs))) by (apply in_map_iff; exists (qr, Rnd, ket0_fn); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_introl Hin)))|right; exact Hr].
                ** left; left; reflexivity.
                ** assert (Hsplit : ancs = firstn k ancs ++ (qr, Rnd, ket0_fn) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   destruct (H4 e (eq_ind_r (In e) (in_or_app _ (_ :: _) _ (or_intror (or_intror Hb))) Hsplit)) as [[Heq|[]]|Hr]; [subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qr (map (fun '(q0, _, _) => q0) (skipn (S k) ancs))) by (apply in_map_iff; exists (qr, Rnd, ket0_fn); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_intror Hin)))|right; exact Hr].
        * (* R_meas rem qr: measure qr -> y *)
          destruct Hr_c as [Hrem_r [Hkr_lt ->]].
          destruct Hanc_eq as [Hl [H1 [H2 [H3 H4]]]].
          destruct (ancs_lookup_idx qs0 qs ancs qr Rnd rnd_H_fn Hok (H1 _ (or_introl eq_refl)))
            as [k [Hk [_ Hqr_lk]]].
          destruct (step_meas_amp qs s Rnd qr _ qs' s' r1 Rnd (qstate_dim qs0 + k) HR Hqr_lk Hstep)
            as [y [rem_d [Hdim_r [Hdim_r' [cm [_ [Hcm [_ [Hwit [Hmap' [Hamp' Hunf]]]]]]]]]]].
          destruct (ancs_meas_qamp qs0 qs qs' ancs k qr Rnd rnd_H_fn y rem_d Hdim_r Hdim_r' cm Hqamp Hk Hcm Hwit Hamp')
            as [_ Hqamp'].
          assert (Hdim_pred : qstate_dim qs' = Nat.pred (qstate_dim qs)) by lia.
          set (ancs' := firstn k ancs ++ skipn (S k) ancs).
          assert (Hok' : ancs_map_ok qs0 qs' ancs') by exact (ancs_meas_ok qs0 qs qs' ancs k qr Rnd rnd_H_fn Hok Hk Hdim_pred Hmap').
          simpl in Hunf; simpl in Hunf; rewrite subst_expr_P_R_at in Hunf.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (R_send rem y), a_st, b_st, e_st, env, ancs'; bc_split_inv.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- bc_none Hstep Hnone.
          -- exact Hok'.
          -- exact Hqamp'.
          -- exists k_done, k_r, k_a, env_r, None, a_anc, b_anc; bc_split_coup; try (match goal with |- let _ := _ in _ => simpl; split; [|split; [|split; [|split]]] end).
             ++ simpl in Hl |- *; unfold ancs'; rewrite length_app, length_firstn, length_skipn;
                  assert (k < length ancs) by (apply nth_error_Some; congruence); lia.
             ++ intros e []; contradiction.
             ++ intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qr, Rnd, rnd_H_fn) :: skipn (S k) ancs).
                { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                specialize (H2 e He); rewrite Hsplit in H2; apply in_app_or in H2 as [Ha|[Heq|Hb]].
                ** unfold ancs'; apply in_or_app; left; exact Ha.
                ** destruct a_anc as [[[qa ?] ?]|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                ** unfold ancs'; apply in_or_app; right; exact Hb.
             ++ intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qr, Rnd, rnd_H_fn) :: skipn (S k) ancs).
                { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                specialize (H3 e He); rewrite Hsplit in H3; apply in_app_or in H3 as [Ha|[Heq|Hb]].
                ** unfold ancs'; apply in_or_app; left; exact Ha.
                ** destruct b_anc as [[[qb ?] ?]|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                ** unfold ancs'; apply in_or_app; right; exact Hb.
             ++ intros e He; unfold ancs' in He; apply in_app_or in He as [Ha|Hb].
                ** assert (Hsplit : ancs = firstn k ancs ++ (qr, Rnd, rnd_H_fn) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   destruct (H4 e (eq_ind_r (In e) (in_or_app _ _ _ (or_introl Ha)) Hsplit)) as [[Heq|[]]|Hr]; [subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qr (map (fun '(q0, _, _) => q0) (firstn k ancs))) by (apply in_map_iff; exists (qr, Rnd, rnd_H_fn); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_introl Hin)))|right; exact Hr].
                ** assert (Hsplit : ancs = firstn k ancs ++ (qr, Rnd, rnd_H_fn) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   destruct (H4 e (eq_ind_r (In e) (in_or_app _ (_ :: _) _ (or_intror (or_intror Hb))) Hsplit)) as [[Heq|[]]|Hr]; [subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qr (map (fun '(q0, _, _) => q0) (skipn (S k) ancs))) by (apply in_map_iff; exists (qr, Rnd, rnd_H_fn); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_intror Hin)))|right; exact Hr].
      + (* Tau Alice *)
        apply Hno_bad_if_not_be; [discriminate|intros sv' ->].
        destruct a_st as [rem|rem qa x' done ops|rem qa| | | |rem_ys|]; simpl in HA; try bc_bad_tau.
        * (* A_idle rem: newq *)
          destruct rem as [|x' rem']; simpl in HA; [bc_bad_tau|].
          destruct Ha_c as [Hrem_a [-> Hb_ok]].
          assert (Hka_lt : k_a < length xs) by (destruct (skipn k_a xs) eqn:Es; [discriminate|simpl in Hrem_a; inversion Hrem_a; apply Nat.lt_le_trans with (m := length xs); [|lia]; apply not_ge; intro Hge; rewrite skipn_all2 in Es by exact Hge; discriminate]).
          assert (Hx'_eq : x' = nth k_a xs false).
          { replace k_a with (k_a + 0) by lia; rewrite <- nth_skipn, <- Hrem_a; reflexivity. }
          destruct (step_newq_amp qs s Alice _ qs' s' r1 HA Hstep)
            as [qa [Hfresh [Hdim1 [Hqa1 [Hneq1 [Hamp1 [Hunf _]]]]]]].
          assert (Hproc_eq : subst_expression_in_process 0 0 (Val (QVal qa))
              (if x' then X (Var 0) (if x then H (Var 0) (Bob .+ BC.data <. Var 0 .>; (BC.P_A_rec x rem' xs))
                                     else Bob .+ BC.data <. Var 0 .>; (BC.P_A_rec x rem' xs))
               else if x then H (Var 0) (Bob .+ BC.data <. Var 0 .>; (BC.P_A_rec x rem' xs))
                    else Bob .+ BC.data <. Var 0 .>; (BC.P_A_rec x rem' xs)) =
            run_u1 (alice_ops x x') qa (Bob .+ BC.data <. Val (QVal qa) .>; (BC.P_A_rec x rem' xs))).
          { unfold alice_ops; destruct x', x; simpl; rewrite !subst_expr_P_A_rec_at; reflexivity. }
          rewrite Hproc_eq in Hunf.
          destruct (alice_ops x x') as [|aop aops] eqn:Eops.
          -- assert (Hfa_k : alice_fn x x' = ket0_fn) by (unfold alice_fn; rewrite Eops; reflexivity).
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists r_st, (A_send rem' qa), b_st, e_st, env, (ancs ++ (qa, Alice, ket0_fn) :: nil); bc_split_inv.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exact (ancs_newq_ok qs0 qs qs' ancs Alice qa Hok Hfresh Hdim1 Hqa1 Hneq1).
             ++ exact (ancs_newq_qamp qs0 qs qs' ancs Alice qa Hdim1 Hqamp Hamp1).
             ++ exists k_done, k_r, k_a, env_r, r_anc, (Some (qa, x', ket0_fn)), b_anc; bc_split_coup.
                ** split; [destruct (skipn k_a xs) eqn:Es; [discriminate|];
                     inversion Hrem_a; subst; replace (S k_a) with (1 + k_a) by lia;
                     rewrite <- (skipn_skipn 1 k_a xs), Es; reflexivity|
                   split; [exact Hka_lt|rewrite <- Hx'_eq, Hfa_k; reflexivity]].
                ** destruct Hanc_eq as [Hl [H1 [H2 [H3 H4]]]]; simpl in Hl |- *; repeat split.
                   --- rewrite length_app; simpl; lia.
                   --- intros e He; apply in_or_app; left; exact (H1 e He).
                   --- intros e [<-|[]]; apply in_or_app; right; left; reflexivity.
                   --- intros e He; apply in_or_app; left; exact (H3 e He).
                   --- intros e He; apply in_app_or in He as [He|[<-|[]]];
                        [destruct (H4 e He) as [H'|[[]|H']]; auto|right; left; left; reflexivity].
                ** destruct r_anc as [qr|]; [|trivial].
                   intro Heq; subst qr; apply Hfresh.
                   destruct r_st;
                   try solve [destruct Hr_c as [_ Hro]; discriminate];
                   try solve [destruct Hr_c as [_ [_ Hro]]; discriminate];
                   destruct Hanc_eq as [_ [H1 _]];
                   destruct (ancs_lookup_idx qs0 qs ancs qa Rnd _ Hok (H1 _ (or_introl eq_refl))) as [k [_ [_ Hlk]]];
                   apply in_map_iff; exists (qa, (Rnd, qstate_dim qs0 + k));
                   (split; [reflexivity | apply (proj2 (proj2 (specs _ _ _) qa _)); exact Hlk]).
                ** destruct b_anc as [[[qb ?] ?]|]; [|trivial].
                   intro Heq; subst qb; apply Hfresh.
                   destruct Hanc_eq as [_ [_ [_ [H3 _]]]].
                   destruct (ancs_lookup_idx qs0 qs ancs qa Bob _ Hok (H3 _ (or_introl eq_refl))) as [k [_ [_ Hlk]]].
                   apply in_map_iff; exists (qa, (Bob, qstate_dim qs0 + k)); split; [reflexivity|].
                   apply (proj2 (proj2 (specs _ _ _) qa _)); exact Hlk.
          -- eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists r_st, (A_u1 rem' qa x' nil (aop :: aops)), b_st, e_st, env, (ancs ++ (qa, Alice, ket0_fn) :: nil); bc_split_inv.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exact (ancs_newq_ok qs0 qs qs' ancs Alice qa Hok Hfresh Hdim1 Hqa1 Hneq1).
             ++ exact (ancs_newq_qamp qs0 qs qs' ancs Alice qa Hdim1 Hqamp Hamp1).
             ++ exists k_done, k_r, k_a, env_r, r_anc, (Some (qa, x', ket0_fn)), b_anc; bc_split_coup.
                ** split; [destruct (skipn k_a xs) eqn:Es; [discriminate|];
                     inversion Hrem_a; subst; replace (S k_a) with (1 + k_a) by lia;
                     rewrite <- (skipn_skipn 1 k_a xs), Es; reflexivity|
                   repeat split; try assumption; try reflexivity; try discriminate; try (simpl; exact (eq_sym Eops))].
                ** destruct Hanc_eq as [Hl [H1 [H2 [H3 H4]]]]; simpl in Hl |- *; repeat split.
                   --- rewrite length_app; simpl; lia.
                   --- intros e He; apply in_or_app; left; exact (H1 e He).
                   --- intros e [<-|[]]; apply in_or_app; right; left; reflexivity.
                   --- intros e He; apply in_or_app; left; exact (H3 e He).
                   --- intros e He; apply in_app_or in He as [He|[<-|[]]];
                        [destruct (H4 e He) as [H'|[[]|H']]; auto|right; left; left; reflexivity].
                ** destruct r_anc as [qr|]; [|trivial].
                   intro Heq; subst qr; apply Hfresh.
                   destruct r_st;
                   try solve [destruct Hr_c as [_ Hro]; discriminate];
                   try solve [destruct Hr_c as [_ [_ Hro]]; discriminate];
                   destruct Hanc_eq as [_ [H1 _]];
                   destruct (ancs_lookup_idx qs0 qs ancs qa Rnd _ Hok (H1 _ (or_introl eq_refl))) as [k [_ [_ Hlk]]];
                   apply in_map_iff; exists (qa, (Rnd, qstate_dim qs0 + k));
                   (split; [reflexivity | apply (proj2 (proj2 (specs _ _ _) qa _)); exact Hlk]).
                ** destruct b_anc as [[[qb ?] ?]|]; [|trivial].
                   intro Heq; subst qb; apply Hfresh.
                   destruct Hanc_eq as [_ [_ [_ [H3 _]]]].
                   destruct (ancs_lookup_idx qs0 qs ancs qa Bob _ Hok (H3 _ (or_introl eq_refl))) as [k [_ [_ Hlk]]].
                   apply in_map_iff; exists (qa, (Bob, qstate_dim qs0 + k)); split; [reflexivity|].
                   apply (proj2 (proj2 (specs _ _ _) qa _)); exact Hlk.
        * (* A_u1 rem qa x' done ops *)
          destruct Ha_c as [Hrem_a [Hka_lt [Hx'_eq [Hops [-> Hops_ne]]]]].
          destruct ops as [|op ops']; [contradiction|].
          destruct Hanc_eq as [Hl [H1 [H2 [H3 H4]]]].
          destruct (ancs_lookup_idx qs0 qs ancs qa Alice (eval_u1_fn done ket0_fn) Hok (H2 _ (or_introl eq_refl)))
            as [k [Hk [_ Hqa_lk]]].
          assert (Hstep_u : exists (Hdim1 : qstate_dim qs' = qstate_dim qs),
            qstate_map qs' = qstate_map qs /\
            (forall g0, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g0 =
               amp (qstate_dim qs)
                 (uc_eval (match op with
                           | OpH => @SQIR.H (qstate_dim qs) (qstate_dim qs0 + k)
                           | OpS => @SQIR.P (qstate_dim qs) (qstate_dim qs0 + k)
                           | OpT => @SQIR.T (qstate_dim qs) (qstate_dim qs0 + k)
                           end) × qstate_vec qs) g0) /\
            unfoldM (insert s Alice (run_u1 ops' qa (Bob .+ BC.data <. Val (QVal qa) .>; (BC.P_A_rec x rem xs)))) s').
          { destruct op; simpl in HA;
            destruct (step_unitary_1_amp qs s Alice _ qa _ qs' s' r1 Alice (qstate_dim qs0 + k) HA Hqa_lk Hstep)
              as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]];
            exists Hdim1; repeat split; assumption. }
          destruct Hstep_u as [Hdim1 [Hmap1 [Hamp1 Hunf]]].
          set (fa' := eval_u1_fn (done ++ op :: nil) ket0_fn).
          set (ancs' := firstn k ancs ++ (qa, Alice, fa') :: skipn (S k) ancs).
          assert (Hok' : ancs_map_ok qs0 qs' ancs')
            by exact (ancs_update_nth_ok qs0 qs qs' ancs k qa Alice Alice (eval_u1_fn done ket0_fn) fa' Hok Hk Hdim1 (eq_trans (f_equal (fun mp : finite_map qubit_reference (participant * nat) => mp qa) Hmap1) Hqa_lk) (fun r _ => f_equal (fun mp : finite_map qubit_reference (participant * nat) => mp r) Hmap1)).
          assert (Hqamp_mid : ancs_qamp qs0 qs' (firstn k ancs ++ (qa, Alice, apply_u1_fn op (eval_u1_fn done ket0_fn)) :: skipn (S k) ancs))
            by exact (ancs_u1_qamp qs0 qs qs' ancs k qa Alice (eval_u1_fn done ket0_fn) op Hdim1 Hqamp Hk Hamp1).
          assert (Hk_mid : nth_error (firstn k ancs ++ (qa, Alice, apply_u1_fn op (eval_u1_fn done ket0_fn)) :: skipn (S k) ancs) k =
                           Some (qa, Alice, apply_u1_fn op (eval_u1_fn done ket0_fn))).
          { assert (Hk_lt : k < length ancs) by (apply nth_error_Some; congruence).
            rewrite nth_error_app2 by (rewrite length_firstn; lia).
            rewrite length_firstn, Nat.min_l by lia; rewrite Nat.sub_diag; reflexivity. }
          assert (Hext_fa : forall b0, apply_u1_fn op (eval_u1_fn done ket0_fn) b0 = fa' b0).
          { intro b0; unfold fa'; rewrite eval_u1_fn_app; reflexivity. }
          assert (Hqamp' : ancs_qamp qs0 qs' ancs').
          { pose proof (ancs_ext_qamp qs0 qs' _ k qa Alice _ fa' Hqamp_mid Hk_mid Hext_fa) as Hext.
            assert (Hk_lt : k < length ancs) by (apply nth_error_Some; congruence).
            assert (Hlen_f : length (firstn k ancs) = k) by (rewrite length_firstn; lia).
            assert (Hfirst_eq : firstn k (firstn k ancs ++ (qa, Alice, apply_u1_fn op (eval_u1_fn done ket0_fn)) :: skipn (S k) ancs) = firstn k ancs)
              by (rewrite firstn_app, Hlen_f, Nat.sub_diag; simpl; rewrite app_nil_r; apply firstn_all2; lia).
            assert (Hskip_eq : skipn (S k) (firstn k ancs ++ (qa, Alice, apply_u1_fn op (eval_u1_fn done ket0_fn)) :: skipn (S k) ancs) = skipn (S k) ancs)
              by (rewrite skipn_app, Hlen_f; replace (S k - k) with 1 by lia; rewrite skipn_all2 by lia; reflexivity).
            rewrite Hfirst_eq, Hskip_eq in Hext; exact Hext. }
          assert (Hanc_post :
            let r_list := match r_st, r_anc with
                          | R_H _ _, Some qr => (qr, Rnd, ket0_fn) :: nil
                          | R_meas _ _, Some qr => (qr, Rnd, rnd_H_fn) :: nil
                          | _, _ => nil
                          end in
            let b_list := match b_anc with
                          | Some (qb, xb', applied_H) =>
                              (qb, Bob, if applied_H then apply_u1_fn OpH (alice_fn x xb') else alice_fn x xb') :: nil
                          | None => nil
                          end in
            length ancs' = length r_list + length ((qa, Alice, fa') :: nil) + length b_list /\
            (forall e, In e r_list -> In e ancs') /\
            (forall e, In e ((qa, Alice, fa') :: nil) -> In e ancs') /\
            (forall e, In e b_list -> In e ancs') /\
            (forall e, In e ancs' -> In e r_list \/ In e ((qa, Alice, fa') :: nil) \/ In e b_list)).
          { assert (Hsplit : ancs = firstn k ancs ++ (qa, Alice, eval_u1_fn done ket0_fn) :: skipn (S k) ancs).
            { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
            simpl in Hl |- *; repeat split.
            - unfold ancs'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn;
                assert (k < length ancs) by (apply nth_error_Some; congruence); replace (Nat.min k (length ancs) + S (length ancs - S k)) with (length ancs) by lia; exact Hl.
            - intros e He; specialize (H1 e He); rewrite Hsplit in H1; apply in_app_or in H1 as [Ha|[Heq|Hb]].
              + unfold ancs'; apply in_or_app; left; exact Ha.
              + destruct r_st; destruct r_anc as [qr0|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
              + unfold ancs'; apply in_or_app; right; right; exact Hb.
            - intros e [<-|[]]; unfold ancs'; apply in_or_app; right; left; reflexivity.
            - intros e He; specialize (H3 e He); rewrite Hsplit in H3; apply in_app_or in H3 as [Ha|[Heq|Hb]].
              + unfold ancs'; apply in_or_app; left; exact Ha.
              + destruct b_anc as [[[qb ?] ?]|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
              + unfold ancs'; apply in_or_app; right; right; exact Hb.
            - intros e He; unfold ancs' in He; apply in_app_or in He as [Ha|[<-|Hb]].
              + destruct (H4 e (eq_ind_r (In e) (in_or_app _ _ _ (or_introl Ha)) Hsplit)) as [Hr|[[Heq|[]]|Hb']]; [left; exact Hr|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (firstn k ancs))) by (apply in_map_iff; exists (qa, Alice, eval_u1_fn done ket0_fn); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_introl Hin)))|right; right; exact Hb'].
              + right; left; left; reflexivity.
              + destruct (H4 e (eq_ind_r (In e) (in_or_app _ (_ :: _) _ (or_intror (or_intror Hb))) Hsplit)) as [Hr|[[Heq|[]]|Hb']]; [left; exact Hr|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (skipn (S k) ancs))) by (apply in_map_iff; exists (qa, Alice, eval_u1_fn done ket0_fn); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_intror Hin)))|right; right; exact Hb']. }
          destruct ops' as [|op2 ops2].
          -- (* Finished all gates -> A_send rem qa *)
             assert (Hfa_alice : fa' = alice_fn x x') by (unfold fa', alice_fn; rewrite Hops; reflexivity).
             unfold ancs' in Hok', Hqamp', Hanc_post; rewrite Hfa_alice in Hok', Hqamp', Hanc_post.
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists r_st, (A_send rem qa), b_st, e_st, env, (firstn k ancs ++ (qa, Alice, alice_fn x x') :: skipn (S k) ancs); bc_split_inv; try assumption.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists k_done, k_r, k_a, env_r, r_anc, (Some (qa, x', alice_fn x x')), b_anc; bc_split_coup.
                ** split; [assumption | split; [assumption | rewrite <- Hx'_eq; reflexivity]].
          -- (* More gates remain -> stay in A_u1 *)
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists r_st, (A_u1 rem qa x' (done ++ op :: nil) (op2 :: ops2)), b_st, e_st, env, ancs'; bc_split_inv; try assumption.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists k_done, k_r, k_a, env_r, r_anc, (Some (qa, x', fa')), b_anc; bc_split_coup.
                ** repeat split; try assumption; try reflexivity; try discriminate; rewrite <- app_assoc; exact Hops.
        * destruct rem_ys; simpl in HA; bc_bad_tau.
      + (* Tau Bob *)
        apply Hno_bad_if_not_be; [discriminate|intros sv' ->].
        destruct b_st as [rem|rem y|rem y qa|rem y qa|rem y qa| | | |rem_ys| |ok|]; simpl in HB; try bc_bad_tau.
        * destruct rem; simpl in HB; bc_bad_tau.
        * (* B_if rem y qa *)
          destruct Hb_c as [Hrem_b [Hkd_lt [Henv_b [-> [Hsv Hest]]]]].
          assert (Henv_y : nth_error env 1 = Some (Primitives.Bool y)) by (rewrite Henv_b; reflexivity).
          assert (Henv_qa : nth_error env 0 = Some (QVal qa)) by (rewrite Henv_b; reflexivity).
          simpl in HB; rewrite Henv_b in HB; simpl in HB.
          destruct (step_inv_If qs s Bob _ _ _ qs' s' r1 HB Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
            (destruct y; simpl in Hev; try discriminate; subst qs').
          -- eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists r_st, a_st, (B_meas rem false qa), e_st, env, ancs; bc_split_inv; try assumption.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; simpl; rewrite Henv_b; simpl; reflexivity.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists k_done, k_r, k_a, env_r, r_anc, a_anc, (Some (qa, nth k_done xs false, false)); bc_split_coup.
                destruct Hsync; auto.
          -- eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists r_st, a_st, (B_H rem true qa), e_st, env, ancs; bc_split_inv; try assumption.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; simpl; rewrite Henv_b; simpl; reflexivity.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists k_done, k_r, k_a, env_r, r_anc, a_anc, (Some (qa, nth k_done xs false, false)); bc_split_coup.
                destruct Hsync; auto.
        * (* B_H rem y qa: apply H qa *)
          destruct Hb_c as [Hrem_b [Hkd_lt [Hy_t [Henv_b [-> [Hsv Hest]]]]]].
          assert (Henv_qa : nth_error env 0 = Some (QVal qa)) by (rewrite Henv_b; reflexivity).
          simpl in HB; rewrite Henv_b in HB; simpl in HB.
          destruct Hanc_eq as [Hl [H1 [H2 [H3 H4]]]].
          destruct (ancs_lookup_idx qs0 qs ancs qa Bob (alice_fn x (nth k_done xs false)) Hok (H3 _ (or_introl eq_refl)))
            as [k [Hk [_ Hqa_lk]]].
          destruct (step_unitary_1_amp qs s Bob UH qa _ qs' s' r1 Bob (qstate_dim qs0 + k) HB Hqa_lk Hstep)
            as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
          set (ancs' := firstn k ancs ++ (qa, Bob, apply_u1_fn OpH (alice_fn x (nth k_done xs false))) :: skipn (S k) ancs).
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists r_st, a_st, (B_meas rem y qa), e_st, env, ancs'; bc_split_inv; try assumption.
          -- bc_unf_one Hunf Hnr.
          -- bc_unf_one Hunf Hnr.
          -- rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; simpl; rewrite Henv_b; simpl; reflexivity.
          -- bc_unf_one Hunf Hnr.
          -- bc_none Hstep Hnone.
          -- exact (ancs_update_nth_ok qs0 qs qs' ancs k qa Bob Bob _ _ Hok Hk Hdim1 (eq_trans (f_equal (fun mp : finite_map qubit_reference (participant * nat) => mp qa) Hmap1) Hqa_lk) (fun r _ => f_equal (fun mp : finite_map qubit_reference (participant * nat) => mp r) Hmap1)).
          -- exact (ancs_u1_qamp qs0 qs qs' ancs k qa Bob _ OpH Hdim1 Hqamp Hk Hamp1).
          -- exists k_done, k_r, k_a, env_r, r_anc, a_anc, (Some (qa, nth k_done xs false, y)); bc_split_coup; try (match goal with |- let _ := _ in _ => simpl; split; [|split; [|split; [|split]]] end).
             ++ simpl in Hl |- *; unfold ancs'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn;
                  assert (k < length ancs) by (apply nth_error_Some; congruence); replace (Nat.min k (length ancs) + S (length ancs - S k)) with (length ancs) by lia; exact Hl.
             ++ intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, alice_fn x (nth k_done xs false)) :: skipn (S k) ancs).
                { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                specialize (H1 e He); rewrite Hsplit in H1; apply in_app_or in H1 as [Ha|[Heq|Hb]].
                ** unfold ancs'; apply in_or_app; left; exact Ha.
                ** destruct r_st; destruct r_anc as [qr_tmp|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                ** unfold ancs'; apply in_or_app; right; right; exact Hb.
             ++ intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, alice_fn x (nth k_done xs false)) :: skipn (S k) ancs).
                { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                specialize (H2 e He); rewrite Hsplit in H2; apply in_app_or in H2 as [Ha|[Heq|Hb]].
                ** unfold ancs'; apply in_or_app; left; exact Ha.
                ** destruct a_anc as [[[qa' ?] ?]|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                ** unfold ancs'; apply in_or_app; right; right; exact Hb.
             ++ intros e [<-|[]]; subst y; unfold ancs'; apply in_or_app; right; left; reflexivity.
             ++ intros e He; unfold ancs' in He; apply in_app_or in He as [Ha|[<-|Hb]].
                ** assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, alice_fn x (nth k_done xs false)) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   destruct (H4 e (eq_ind_r (In e) (in_or_app _ _ _ (or_introl Ha)) Hsplit)) as [H'|[H'|[Heq|[]]]]; [left; exact H'|right; left; exact H'|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (firstn k ancs))) by (apply in_map_iff; exists (qa, Bob, alice_fn x (nth k_done xs false)); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_introl Hin)))].
                ** subst y; right; right; left; reflexivity.
                ** assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, alice_fn x (nth k_done xs false)) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   destruct (H4 e (eq_ind_r (In e) (in_or_app _ (_ :: _) _ (or_intror (or_intror Hb))) Hsplit)) as [H'|[H'|[Heq|[]]]]; [left; exact H'|right; left; exact H'|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (skipn (S k) ancs))) by (apply in_map_iff; exists (qa, Bob, alice_fn x (nth k_done xs false)); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_intror Hin)))].
        * (* B_meas rem y qa: measure qa -> z *)
          destruct Hb_c as [Hrem_b [Hkd_lt [Henv_b [-> [Hsv Hest]]]]].
          assert (Henv_qa : nth_error env 0 = Some (QVal qa)) by (rewrite Henv_b; reflexivity).
          simpl in HB; rewrite Henv_b in HB; simpl in HB.
          destruct Hanc_eq as [Hl [H1 [H2 [H3 H4]]]].
          set (fb := if y then apply_u1_fn OpH (alice_fn x (nth k_done xs false)) else alice_fn x (nth k_done xs false)).
          destruct (ancs_lookup_idx qs0 qs ancs qa Bob fb Hok (H3 _ (or_introl eq_refl)))
            as [k [Hk [_ Hqa_lk]]].
          destruct (step_meas_amp qs s Bob qa _ qs' s' r1 Bob (qstate_dim qs0 + k) HB Hqa_lk Hstep)
            as [z [rem_d [Hdim_r [Hdim_r' [cm [_ [Hcm [_ [Hwit [Hmap' [Hamp' Hunf]]]]]]]]]]].
          destruct (ancs_meas_qamp qs0 qs qs' ancs k qa Bob fb z rem_d Hdim_r Hdim_r' cm Hqamp Hk Hcm Hwit Hamp')
            as [Hfb_nz Hqamp'].
          assert (Hz_corr : y = x -> z = nth k_done xs false).
          { intro Hyx; unfold fb in Hfb_nz; subst y.
            destruct x; [exact (bc_correct_outcome true _ z Hfb_nz eq_refl)|exact (bc_correct_outcome_false false _ z Hfb_nz eq_refl)]. }
          assert (Hdim_pred : qstate_dim qs' = Nat.pred (qstate_dim qs)) by lia.
          set (ancs' := firstn k ancs ++ skipn (S k) ancs).
          assert (Hok' : ancs_map_ok qs0 qs' ancs') by exact (ancs_meas_ok qs0 qs qs' ancs k qa Bob fb Hok Hk Hdim_pred Hmap').
          rewrite subst_proc_val_comm in Hunf.
          set (env_r' := Primitives.Bool z :: QVal qa :: Primitives.Bool y :: env_r).
          assert (Henv' : bc_rounds_env_ok x xs (S k_done) env_r').
          { destruct Henv as [Hlen_e Hre]; split; [unfold env_r'; simpl; lia|].
            intros [|j'] Hj'.
            - exists z, y, qa; repeat split; try reflexivity.
              replace (S k_done - 1 - 0) with k_done by lia; exact Hz_corr.
            - destruct (Hre j' ltac:(lia)) as [z' [y' [qa' [H1' [H2' [H3' Hc']]]]]].
              exists z', y', qa'; repeat split.
              + unfold env_r'; replace (3 * S j') with (S (S (S (3 * j')))) by lia; exact H1'.
              + unfold env_r'; replace (3 * S j' + 1) with (S (S (S (3 * j' + 1)))) by lia; exact H2'.
              + unfold env_r'; replace (3 * S j' + 2) with (S (S (S (3 * j' + 2)))) by lia; exact H3'.
              + replace (S k_done - 1 - S j') with (k_done - 1 - j') by lia; exact Hc'. }
          destruct (Nat.lt_ge_cases (S k_done) (length xs)) as [Hmore|Hlast].
          -- eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists r_st, a_st, (B_recv_y rem), e_st, env_r', ancs'; bc_split_inv; try assumption.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists (S k_done), k_r, k_a, env_r', r_anc, a_anc, None; bc_split_coup; try (match goal with |- let _ := _ in _ => simpl; split; [|split; [|split; [|split]]] end).
                ** simpl in Hl |- *; unfold ancs'; rewrite length_app, length_firstn, length_skipn;
                     assert (k < length ancs) by (apply nth_error_Some; congruence); lia.
                ** intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, fb) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   specialize (H1 e He); rewrite Hsplit in H1; apply in_app_or in H1 as [Ha|[Heq|Hb]].
                   --- unfold ancs'; apply in_or_app; left; exact Ha.
                   --- destruct r_st; destruct r_anc as [qr_tmp|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                   --- unfold ancs'; apply in_or_app; right; exact Hb.
                ** intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, fb) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   specialize (H2 e He); rewrite Hsplit in H2; apply in_app_or in H2 as [Ha|[Heq|Hb]].
                   --- unfold ancs'; apply in_or_app; left; exact Ha.
                   --- destruct a_anc as [[[qa' ?] ?]|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                   --- unfold ancs'; apply in_or_app; right; exact Hb.
                ** intros e []; contradiction.
                ** intros e He; unfold ancs' in He; apply in_app_or in He as [Ha|Hb].
                   --- assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, fb) :: skipn (S k) ancs).
                       { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                       destruct (H4 e (eq_ind_r (In e) (in_or_app _ _ _ (or_introl Ha)) Hsplit)) as [H'|[H'|[Heq|[]]]]; [left; exact H'|right; left; exact H'|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (firstn k ancs))) by (apply in_map_iff; exists (qa, Bob, fb); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_introl Hin)))].
                   --- assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, fb) :: skipn (S k) ancs).
                       { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                       destruct (H4 e (eq_ind_r (In e) (in_or_app _ (_ :: _) _ (or_intror (or_intror Hb))) Hsplit)) as [H'|[H'|[Heq|[]]]]; [left; exact H'|right; left; exact H'|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (skipn (S k) ancs))) by (apply in_map_iff; exists (qa, Bob, fb); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_intror Hin)))].
          -- assert (Hrem0 : rem = 0) by lia; rewrite Hrem0 in *.
             assert (Hsk_eq : S k_done = length xs) by lia.
             rewrite Hsk_eq in Henv'.
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists r_st, a_st, B_recv_stop, e_st, env_r', ancs'; bc_split_inv; try assumption.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists (length xs), k_r, k_a, env_r', r_anc, a_anc, None; bc_split_coup; try (match goal with |- let _ := _ in _ => simpl; split; [|split; [|split; [|split]]] end).
                ** simpl in Hl |- *; unfold ancs'; rewrite length_app, length_firstn, length_skipn;
                     assert (k < length ancs) by (apply nth_error_Some; congruence); lia.
                ** intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, fb) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   specialize (H1 e He); rewrite Hsplit in H1; apply in_app_or in H1 as [Ha|[Heq|Hb]].
                   --- unfold ancs'; apply in_or_app; left; exact Ha.
                   --- destruct r_st; destruct r_anc as [qr_tmp|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                   --- unfold ancs'; apply in_or_app; right; exact Hb.
                ** intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, fb) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   specialize (H2 e He); rewrite Hsplit in H2; apply in_app_or in H2 as [Ha|[Heq|Hb]].
                   --- unfold ancs'; apply in_or_app; left; exact Ha.
                   --- destruct a_anc as [[[qa' ?] ?]|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                   --- unfold ancs'; apply in_or_app; right; exact Hb.
                ** intros e []; contradiction.
                ** intros e He; unfold ancs' in He; apply in_app_or in He as [Ha|Hb].
                   --- assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, fb) :: skipn (S k) ancs).
                       { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                       destruct (H4 e (eq_ind_r (In e) (in_or_app _ _ _ (or_introl Ha)) Hsplit)) as [H'|[H'|[Heq|[]]]]; [left; exact H'|right; left; exact H'|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (firstn k ancs))) by (apply in_map_iff; exists (qa, Bob, fb); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_introl Hin)))].
                   --- assert (Hsplit : ancs = firstn k ancs ++ (qa, Bob, fb) :: skipn (S k) ancs).
                       { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                       destruct (H4 e (eq_ind_r (In e) (in_or_app _ (_ :: _) _ (or_intror (or_intror Hb))) Hsplit)) as [H'|[H'|[Heq|[]]]]; [left; exact H'|right; left; exact H'|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (skipn (S k) ancs))) by (apply in_map_iff; exists (qa, Bob, fb); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_intror Hin)))].
        * destruct rem_ys as [|rem_ys']; simpl in HB; [|bc_bad_tau].
          destruct Hb_c as [Hkd_m [_ [-> [Hsv [Hest Henv_b]]]]].
          rewrite Nat.sub_0_r, firstn_all in Henv_b.
          subst k_done env.
          destruct (step_inv_If qs s Bob _ _ _ qs' s' r1 HB Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]]; subst qs'.
          -- exfalso.
             rewrite (eval_verification_expression_true x xs env_r Henv) in Hev; discriminate.
          -- eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists r_st, a_st, (B_send_res true), e_st, (rev (map (fun b => Primitives.Bool b) xs) ++ Primitives.Bool x :: Primitives.Bool false :: env_r), ancs; bc_split_inv; try assumption.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists (length xs), k_r, k_a, env_r, r_anc, a_anc, None; bc_split_coup.
                destruct a_st; try exact Ha_c; destruct Ha_c as [? [? Hm]];
                  try contradiction; repeat split; try assumption; rewrite Nat.sub_0_r, skipn_all in Hm; exact Hm.
        * (* B_verify: IF verification_expression m m THEN verified ELSE notVerified *)
          destruct Hb_c as [Hkd_m [-> [Hsv [Hest Henv_b]]]].
          subst k_done env.
          simpl in HB.
          try rewrite subst_env_proc_ite in HB.
          destruct (step_inv_If qs s Bob _ _ _ qs' s' r1 HB Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]]; subst qs'.
          -- exfalso.
             rewrite (eval_verification_expression_true x xs env_r Henv) in Hev; discriminate.
          -- eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists r_st, a_st, (B_send_res true), e_st, (rev (map (fun b => Primitives.Bool b) xs) ++ Primitives.Bool x :: Primitives.Bool false :: env_r), ancs; bc_split_inv; try assumption.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_unf_one Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists (length xs), k_r, k_a, env_r, r_anc, a_anc, None; bc_split_coup.
      + (* Tau Env *)
        destruct e_st; simpl in HE; bc_bad_tau.
    - (* Transmit step: p1, p2 in {Rnd, Alice, Bob, Env} *)
      destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]];
        try solve [match type of Hstep with
          | step _ (Transmit ?p1 ?p2 _ _) _ _ =>
              let dp p :=
                match p with
                | Rnd => try (destruct r_st as [rem_r| | |]; simpl in HR; try (destruct rem_r; simpl in HR))
                | Alice => try (destruct a_st as [rem_a|rem_a ? ? ? ops| | | | |rem_ya|]; simpl in HA; try (destruct rem_a; simpl in HA); try (destruct ops as [|[]]; simpl in HA); try (destruct rem_ya; simpl in HA))
                | Bob => try (destruct b_st as [rem_b| | | | | | | |rem_yb| | |]; simpl in HB; try (destruct rem_b; simpl in HB); try (destruct rem_yb; simpl in HB))
                | Env => try (destruct e_st; simpl in HE)
                end in
              dp p1; dp p2; simpl in HR, HA, HB, HE; bc_bad_tx Hnr
          end].
      + (* Rnd -> Bob (y) *)
        apply Hno_bad_if_not_be; [intros ? ? ? ? Heq Hp1 Hp2; inversion Heq; subst; discriminate|intros sv' ->].
        destruct r_st as [rem_r| | |rem b]; simpl in HR; try (destruct rem_r; simpl in HR); try bc_bad_tx Hnr.
        destruct b_st as [rem_b| | | | | | | |rem_ys| | |]; simpl in HB; try (destruct rem_b; simpl in HB); try (destruct rem_ys; simpl in HB); try bc_bad_tx Hnr;
            try (simpl in Ha_c; destruct Ha_c as [_ [_ Hfalse]]; contradiction); try (simpl in Hb_c; destruct Hb_c as [? [? _]]; lia).
        destruct Hr_c as [Hrem_r [Hkr_lt ->]].
        destruct Hb_c as [Hrem_b [Hkd_lt [Henv_b [-> [Hsv Hest]]]]].
        destruct (step_comm_C_val qs s Rnd Bob l BC.lb v (Primitives.Bool b) qs' s' r1 _ _
          ltac:(intros ? Heq; discriminate) HR HB Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
        simpl in Hnth; inversion Hnth; subst qs'.
        replace Q with (subst_env_proc env 1 (Alice .& BC.data .; (let next := p_measure (Var 0) (BC.P_B_data rem_b (length xs) g) in IF ((Var 1) .=. (Val (Primitives.Bool true))) THEN H (Var 0) next ELSE next))) in Hunf by (subst Q; reflexivity).
        rewrite subst_proc_val_comm, Henv_b in Hunf.
        eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
        exists (R_idle rem), a_st, (B_recv_x rem_b b), e_st, (Primitives.Bool b :: env_r), ancs; bc_split_inv; try assumption.
        * bc_unf_two Rnd Bob Hunf Hnr.
        * bc_unf_two Rnd Bob Hunf Hnr.
        * bc_unf_two Rnd Bob Hunf Hnr.
        * bc_unf_two Rnd Bob Hunf Hnr.
        * bc_none Hstep Hnone.
        * exists k_done, (S k_r), k_a, env_r, None, a_anc, None; bc_split_coup.
      + (* Alice -> Bob (qa | stop | x | ys) *)
        apply Hno_bad_if_not_be; [intros ? ? ? ? Heq Hp1 Hp2; inversion Heq; subst; discriminate|intros sv' ->].
        destruct a_st as [rem_a|rem_a qa x' done ops|rem_sa qa| | | |rem_ys|]; simpl in HA;
          try (destruct rem_a; simpl in HA); try (destruct ops as [|[]]; simpl in HA); try (destruct rem_ys; simpl in HA); try bc_bad_tx Hnr;
          try (destruct Ha_c as [_ [_ [_ [_ [_ Hne]]]]]; exfalso; exact (Hne eq_refl)).
        * (* A_idle nil = A_stop -> B_recv_stop *)
          destruct b_st as [rem_b| | | | | | | |rem_ys| | |]; simpl in HB;
            try (destruct rem_b; simpl in HB); try (destruct rem_ys; simpl in HB); try bc_bad_tx Hnr;
            try (simpl in Ha_c; destruct Ha_c as [_ [_ Hfalse]]; contradiction); try (simpl in Hb_c; destruct Hb_c as [? [? _]]; lia).
          destruct Hb_c as [Hkd_m [-> [-> [Hsv Hest]]]].
          destruct (step_comm_C_val qs s Alice Bob l BC.stop v (Primitives.Bool false) qs' s' r1 _ _
            ltac:(intros ? Heq; discriminate) HA HB Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
          simpl in Hnth; inversion Hnth; subst qs'.
          replace Q with (subst_env_proc env_r 1 (Alice .+ BC.lb <. (Val (Primitives.Bool g)) .>; (Alice .& BC.lb .; (BC.receive_all Alice (length xs) (BC.P_B_v (length xs)))))) in Hunf by (subst Q; reflexivity).
          rewrite subst_proc_val_comm in Hunf.
          eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists r_st, A_recv_g, B_send_g, e_st, (Primitives.Bool false :: env_r), ancs; bc_split_inv; try assumption.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_none Hstep Hnone.
          -- destruct Ha_c as [_ [-> _]].
             exists k_done, k_r, k_a, env_r, r_anc, None, None; bc_split_coup; exact Hanc_eq.
        * (* A_send rem_a qa -> B_recv_x rem_x y *)
          destruct b_st as [rem_b|rem_x y| | | | | | |rem_ys| | |]; simpl in HB;
            try (destruct rem_b; simpl in HB); try (destruct rem_ys; simpl in HB); try bc_bad_tx Hnr;
            try (simpl in Ha_c; destruct Ha_c as [_ [_ Hfalse]]; contradiction); try (simpl in Hb_c; destruct Hb_c as [? [? _]]; lia).
          destruct Ha_c as [Hrem_a [Hka_lt ->]].
          destruct Hb_c as [Hrem_b [Hkd_lt [Henv_b [-> [Hsv Hest]]]]].
          destruct Hsync as [Hkr_eq Hka_eq]; subst k_a.
          destruct Hanc_eq as [Hl [H1 [H2 [H3 H4]]]].
          destruct (ancs_lookup_idx qs0 qs ancs qa Alice (alice_fn x (nth k_done xs false)) Hok (H2 _ (or_introl eq_refl)))
            as [k [Hk [_ Hqa_lk]]].
          destruct (step_comm_Q_val qs s Alice Bob l BC.data v qa qs' s' r1 _ _ HA HB Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hqa' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; rewrite Hqa_lk in Hlk; inversion Hlk; subst old idx.
          replace Q with (subst_env_proc (Primitives.Bool y :: env_r) 1 (let next := p_measure (Var 0) (BC.P_B_data rem_x (length xs) g) in IF ((Var 1) .=. (Val (Primitives.Bool true))) THEN H (Var 0) next ELSE next)) in Hunf by (subst Q; rewrite Henv_b; reflexivity).
          rewrite subst_proc_val_comm in Hunf.
          set (ancs' := firstn k ancs ++ (qa, Bob, alice_fn x (nth k_done xs false)) :: skipn (S k) ancs).
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists r_st, (A_idle rem_sa), (B_if rem_x y qa), e_st, (QVal qa :: Primitives.Bool y :: env_r), ancs'; bc_split_inv; try assumption.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_none Hstep Hnone.
          -- exact (ancs_update_nth_ok qs0 qs qs' ancs k qa Alice Bob _ _ Hok Hk Hdim1 Hqa' Hneq1).
          -- exact (ancs_transfer_qamp qs0 qs qs' ancs k qa Alice Bob _ Hdim1 Hqamp Hk Hamp1).
          -- exists k_done, k_r, (S k_done), env_r, r_anc, None, (Some (qa, nth k_done xs false, false)); bc_split_coup; try (match goal with |- let _ := _ in _ => simpl; split; [|split; [|split; [|split]]] end).
             ++ simpl in Hl |- *; unfold ancs'; rewrite length_app; cbn [length]; rewrite length_firstn, length_skipn;
                  assert (k < length ancs) by (apply nth_error_Some; congruence); replace (Nat.min k (length ancs) + S (length ancs - S k)) with (length ancs) by lia; lia.
             ++ intros e He; assert (Hsplit : ancs = firstn k ancs ++ (qa, Alice, alice_fn x (nth k_done xs false)) :: skipn (S k) ancs).
                { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                specialize (H1 e He); rewrite Hsplit in H1; apply in_app_or in H1 as [Ha|[Heq|Hb]].
                ** unfold ancs'; apply in_or_app; left; exact Ha.
                ** destruct r_st; destruct r_anc as [qr_tmp|]; simpl in He; try contradiction; destruct He as [He|[]]; subst e; congruence.
                ** unfold ancs'; apply in_or_app; right; right; exact Hb.
             ++ intros e []; contradiction.
             ++ intros e [<-|[]]; unfold ancs'; apply in_or_app; right; left; reflexivity.
             ++ intros e He; unfold ancs' in He; apply in_app_or in He as [Ha|[<-|Hb]].
                ** assert (Hsplit : ancs = firstn k ancs ++ (qa, Alice, alice_fn x (nth k_done xs false)) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   destruct (H4 e (eq_ind_r (In e) (in_or_app _ _ _ (or_introl Ha)) Hsplit)) as [H'|[[Heq|[]]|H']]; [left; exact H'|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (firstn k ancs))) by (apply in_map_iff; exists (qa, Alice, alice_fn x (nth k_done xs false)); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_introl Hin)))|contradiction].
                ** right; right; left; reflexivity.
                ** assert (Hsplit : ancs = firstn k ancs ++ (qa, Alice, alice_fn x (nth k_done xs false)) :: skipn (S k) ancs).
                   { rewrite <- (firstn_skipn k ancs) at 1; f_equal; clear - Hk; revert ancs k Hk; induction ancs; intros [|k'] Hk; simpl in *; try discriminate; [inversion Hk; reflexivity|auto]. }
                   destruct (H4 e (eq_ind_r (In e) (in_or_app _ (_ :: _) _ (or_intror (or_intror Hb))) Hsplit)) as [H'|[[Heq|[]]|H']]; [left; exact H'|subst; destruct Hok as [_ [Hnd _]]; rewrite Hsplit, map_app in Hnd; simpl in Hnd; exfalso; assert (Hin : In qa (map (fun '(q0, _, _) => q0) (skipn (S k) ancs))) by (apply in_map_iff; exists (qa, Alice, alice_fn x (nth k_done xs false)); auto); exact (proj2 (NoDup_remove _ _ _ Hnd) (in_or_app _ _ _ (or_intror Hin)))|contradiction].
        * (* A_stop -> B_recv_stop *)
          destruct b_st as [rem_b| | | | | | | |rem_ys| | |]; simpl in HB;
            try (destruct rem_b; simpl in HB); try (destruct rem_ys; simpl in HB); try bc_bad_tx Hnr;
            try (simpl in Ha_c; destruct Ha_c as [_ [_ Hfalse]]; contradiction); try (simpl in Hb_c; destruct Hb_c as [? [? _]]; lia).
          destruct Hb_c as [Hkd_m [-> [-> [Hsv Hest]]]].
          destruct (step_comm_C_val qs s Alice Bob l BC.stop v (Primitives.Bool false) qs' s' r1 _ _
            ltac:(intros ? Heq; discriminate) HA HB Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
          simpl in Hnth; inversion Hnth; subst qs'.
          replace Q with (subst_env_proc env_r 1 (Alice .+ BC.lb <. (Val (Primitives.Bool g)) .>; (Alice .& BC.lb .; (BC.receive_all Alice (length xs) (BC.P_B_v (length xs)))))) in Hunf by (subst Q; reflexivity).
          rewrite subst_proc_val_comm in Hunf.
          eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists r_st, A_recv_g, B_send_g, e_st, (Primitives.Bool false :: env_r), ancs; bc_split_inv; try assumption.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_none Hstep Hnone.
          -- destruct Ha_c as [_ [-> _]].
             exists k_done, k_r, k_a, env_r, r_anc, None, None; bc_split_coup; exact Hanc_eq.
        * (* A_send_x -> B_recv_xbit *)
          destruct b_st as [rem_b| | | | | | | |rem_ys| | |]; simpl in HB;
            try (destruct rem_b; simpl in HB); try (destruct rem_ys; simpl in HB); try bc_bad_tx Hnr;
            try (simpl in Ha_c; destruct Ha_c as [_ [_ Hfalse]]; contradiction); try (simpl in Hb_c; destruct Hb_c as [? [? _]]; lia).
          destruct Hb_c as [Hkd_m [-> [-> [Hsv Hest]]]].
          destruct (step_comm_C_val qs s Alice Bob l BC.lb v (Primitives.Bool x) qs' s' r1 _ _
            ltac:(intros ? Heq; discriminate) HA HB Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
          simpl in Hnth; inversion Hnth; subst qs'.
          replace Q with (subst_env_proc (Primitives.Bool false :: env_r) 1 (BC.receive_all Alice (length xs) (BC.P_B_v (length xs)))) in Hunf by (subst Q; reflexivity).
          rewrite subst_proc_val_comm in Hunf.
          try rewrite subst_env_proc_BC_send_all_bools in Hunf.
          eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists r_st, (A_send_ys xs), (B_recv_ys (length xs)), e_st, (Primitives.Bool x :: Primitives.Bool false :: env_r), ancs; bc_split_inv; try assumption.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_unf_two Alice Bob Hunf Hnr.
          -- bc_none Hstep Hnone.
          -- destruct Ha_c as [Hka_m [-> _]].
             exists k_done, k_r, k_a, env_r, r_anc, None, None; bc_split_coup;
               try (repeat split; try assumption; try reflexivity; try lia; rewrite Nat.sub_diag; reflexivity);
               try (destruct Hsync; split; lia).
        * (* A_send_ys (b :: rem_ys') -> B_recv_ys (S rem_b') *)
          destruct b_st as [rem_b| | | | | | | |rem_ys_b| | |]; simpl in HB;
            try (destruct rem_b; simpl in HB); try (destruct rem_ys_b; simpl in HB); try bc_bad_tx Hnr;
            try (simpl in Ha_c; destruct Ha_c as [_ [_ Hfalse]]; contradiction); try (simpl in Hb_c; destruct Hb_c as [? [? _]]; lia).
          destruct Hb_c as [Hkd_m [Hrem_le [-> [Hsv [Hest Henv_b]]]]].
          destruct Ha_c as [Hka_m [-> Hrem_eq]].
          destruct (step_comm_C_val qs s Alice Bob l BC.lb v (Primitives.Bool b) qs' s' r1 _ _
            ltac:(intros ? Heq; discriminate) HA HB Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
          simpl in Hnth; inversion Hnth; subst qs'.
          replace Q with (subst_env_proc (rev (map (fun b0 => Primitives.Bool b0) (firstn (length xs - S rem_ys_b) xs)) ++ Primitives.Bool x :: Primitives.Bool false :: env_r) 1 (BC.receive_all Alice rem_ys_b (BC.P_B_v (length xs)))) in Hunf by (subst Q; rewrite Henv_b; reflexivity).
          rewrite subst_proc_val_comm in Hunf.
          set (idx_s := length xs - S rem_ys_b).
          assert (Hidx_lt : idx_s < length xs) by lia.
          assert (Hstep_firstn : firstn (S idx_s) xs = firstn idx_s xs ++ b :: nil).
          { fold idx_s in Hrem_eq; clearbody idx_s; clear - Hrem_eq; revert xs idx_s Hrem_eq; induction xs as [|h t IH]; intros [|k'] H; simpl in *; try discriminate; [inversion H; reflexivity|f_equal; exact (IH k' H)]. }
          assert (Hskip_tl : skipn (S idx_s) xs = rem_ys).
          { assert (H1 : skipn 1 (skipn idx_s xs) = skipn (S idx_s) xs) by (rewrite skipn_skipn; f_equal; lia).
            fold idx_s in Hrem_eq; rewrite <- Hrem_eq in H1; simpl in H1; symmetry; exact H1. }
          destruct rem_ys_b as [|rem_b'].
          -- (* Last bit of xs sent -> Bob enters B_verify! *)
             assert (Hlen_eq : S idx_s = length xs) by lia.
             rewrite Hlen_eq, firstn_all in Hstep_firstn.
             assert (Hrev_eq : Primitives.Bool b :: rev (map (fun b0 => Primitives.Bool b0) (firstn idx_s xs)) =
                               rev (map (fun b0 => Primitives.Bool b0) xs)).
             { rewrite Hstep_firstn at 2; rewrite map_app, rev_app_distr; reflexivity. }
             rewrite Hlen_eq, skipn_all in Hskip_tl.
             eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists r_st, (A_send_ys rem_ys), B_verify, e_st, (Primitives.Bool b :: rev (map (fun b0 => Primitives.Bool b0) (firstn idx_s xs)) ++ Primitives.Bool x :: Primitives.Bool false :: env_r), ancs; bc_split_inv; try assumption.
             ++ bc_unf_two Alice Bob Hunf Hnr.
             ++ bc_unf_two Alice Bob Hunf Hnr.
             ++ bc_unf_two Alice Bob Hunf Hnr.
             ++ bc_unf_two Alice Bob Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists k_done, k_r, k_a, env_r, r_anc, None, None; bc_split_coup.
                ** repeat split; try assumption; try reflexivity; try lia.
                   rewrite app_comm_cons, Hrev_eq; reflexivity.
                ** repeat split; try assumption; try reflexivity; try lia.
                   exact (eq_sym Hskip_tl).
          -- (* More bits remain -> B_recv_ys (S rem_b') *)
             assert (Hrev_eq : Primitives.Bool b :: rev (map (fun b0 => Primitives.Bool b0) (firstn idx_s xs)) =
                               rev (map (fun b0 => Primitives.Bool b0) (firstn (length xs - S rem_b') xs))).
             { replace (length xs - S rem_b') with (S idx_s) by lia.
               rewrite Hstep_firstn, map_app, rev_app_distr; reflexivity. }
             eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists r_st, (A_send_ys rem_ys), (B_recv_ys (S rem_b')), e_st, (Primitives.Bool b :: rev (map (fun b0 => Primitives.Bool b0) (firstn idx_s xs)) ++ Primitives.Bool x :: Primitives.Bool false :: env_r), ancs; bc_split_inv; try assumption.
             ++ bc_unf_two Alice Bob Hunf Hnr.
             ++ bc_unf_two Alice Bob Hunf Hnr.
             ++ bc_unf_two Alice Bob Hunf Hnr.
             ++ bc_unf_two Alice Bob Hunf Hnr.
             ++ bc_none Hstep Hnone.
             ++ exists k_done, k_r, k_a, env_r, r_anc, None, None; bc_split_coup.
                ** repeat split; try assumption; try reflexivity; try lia.
                   rewrite app_comm_cons, Hrev_eq; reflexivity.
                ** repeat split; try assumption; try reflexivity; try lia.
                   replace (length xs - S rem_b') with (S idx_s) by lia; exact (eq_sym Hskip_tl).
      + (* Bob -> Alice (g) *)
        apply Hno_bad_if_not_be; [intros ? ? ? ? Heq Hp1 Hp2; inversion Heq; subst; discriminate|intros sv' ->].
        destruct b_st; simpl in HB; try (destruct rem; simpl in HB); try (destruct rem_ys; simpl in HB); try bc_bad_tx Hnr.
        destruct a_st; simpl in HA; try (destruct rem; simpl in HA); try (destruct ops as [|[]]; simpl in HA); try (destruct rem_ys; simpl in HA); try bc_bad_tx Hnr.
        destruct (step_comm_C_val qs s Bob Alice l BC.lb v (Primitives.Bool g) qs' s' r1 _ _
          ltac:(intros ? Heq; discriminate) HB HA Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
        simpl in Hnth; inversion Hnth; subst Q qs'.
        simpl in Hunf; rewrite subst_expr_send_all_bools_at in Hunf; simpl in Hunf.
        eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
        exists r_st, A_send_x, B_recv_xbit, e_st, env, ancs; bc_split_inv; try assumption.
        * bc_unf_two Bob Alice Hunf Hnr.
        * bc_unf_two Bob Alice Hunf Hnr.
        * bc_unf_two Bob Alice Hunf Hnr.
        * bc_unf_two Bob Alice Hunf Hnr.
        * bc_none Hstep Hnone.
        * exists k_done, k_r, k_a, env_r, r_anc, a_anc, b_anc; bc_split_coup;
            try (exact (proj1 Hb_c)); try (exact (proj1 (proj2 Hb_c))); try (exact (proj1 (proj2 (proj2 Hb_c))));
            try (exact (proj1 (proj2 (proj2 (proj2 Hb_c))))); try (exact (proj2 (proj2 (proj2 (proj2 Hb_c)))));
            try (exact (proj1 Ha_c)); try (exact (proj1 (proj2 Ha_c)));
            try (destruct Hsync; auto).
      + (* Bob -> Env (verified!) *)
        destruct b_st as [rem_b| | | | | | | |rem_ys| |ok|]; simpl in HB;
          try (destruct rem_b; simpl in HB); try (destruct rem_ys; simpl in HB); try bc_bad_tx Hnr;
            try (simpl in Ha_c; destruct Ha_c as [_ [_ Hfalse]]; contradiction); try (simpl in Hb_c; destruct Hb_c as [? [? _]]; lia).
        destruct e_st; simpl in HE; try bc_bad_tx Hnr.
        destruct Hb_c as [Hkd_m [Hok_t [-> [Hsv _]]]]; subst ok.
        destruct (step_comm_C_val qs s Bob Env l BC.verified v (Primitives.Bool false) qs' s' r1 _ _
          ltac:(intros ? Heq; discriminate) HB HE Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
        simpl in Hnth; inversion Hnth; subst Q qs'.
        assert (Hinv' : bc_inv qs0 x xs g true qs s').
        { exists r_st, a_st, B_done, E_done, env, ancs; bc_split_inv; try assumption.
          - bc_unf_two Bob Env Hunf Hnr.
          - bc_unf_two Bob Env Hunf Hnr.
          - bc_unf_two Bob Env Hunf Hnr.
          - bc_unf_two Bob Env Hunf Hnr.
          - bc_none Hstep Hnone.
          - exists k_done, k_r, k_a, env_r, r_anc, a_anc, None; bc_split_coup. }
        destruct (IH r2 true qs s' Hinv' Htail Hfin) as [_ [Hni Hex]].
        split; [intro; left; reflexivity|].
        split; [intro Hc; destruct Hc as [Heq|Htl]; [discriminate Heq|exact (Hni Htl)]|exact Hex].
Qed.

Theorem BitCommitment_correct : BitCommitment_correct_spec.
Proof.
  intros starting_qstate end_state x xs g actions pi Hms Hfin.
  assert (Hinv0 : bc_inv starting_qstate x xs g false starting_qstate (BC.bit_commitment x xs g)).
  { set (m := length xs).
    exists (R_idle m), (A_idle xs),
      (match m with 0 => B_recv_stop | S m' => B_recv_y (S m') end),
      E_wait, nil, nil.
    split; [unfold BC.bit_commitment; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
    split; [unfold BC.bit_commitment; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
    split; [unfold BC.bit_commitment; repeat rewrite insert_neq by discriminate; rewrite insert_eq; unfold BC.P_B, m; destruct (length xs); simpl; rewrite ?subst_env_proc_nil; reflexivity|].
    split; [unfold BC.bit_commitment; rewrite insert_eq; reflexivity|].
    split; [intros pt H1 H2 H3 H4; unfold BC.bit_commitment; repeat rewrite insert_neq by congruence; reflexivity|].
    split; [unfold ancs_map_ok; split; [|split; [|split; [|split]]]|split].
    - simpl; lia.
    - constructor.
    - intros r ow idx Hr; exact Hr.
    - intros [|k'] ? ? ? Hk; discriminate.
    - intros r Hr0 _; exact Hr0.
    - exists Complex.C1, (eq_sym (Nat.add_0_r _)); split; [exact C1_neq_C0|intro g0].
      rewrite amp_transport_state_vector; simpl; lca.
    - exists 0, 0, 0, nil, None, None, None; assert (Hm : m = length xs) by reflexivity; destruct m; repeat split; simpl; try lia; try reflexivity; try (intros j Hj; lia); try (intros ? []); auto. }
  destruct (bc_inv_step starting_qstate x xs g actions end_state pi false starting_qstate (BC.bit_commitment x xs g) Hinv0 Hms Hfin)
    as [Hin [Hni Hex]].
  exact (conj (Hin eq_refl) (conj Hni Hex)).
Qed.
