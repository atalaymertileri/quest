(** * Computational-Basis Amplitude Semantics and Recursion-Free Step Inversion
    ===========================================================================

    Provides a clean, dimension-independent amplitude-entry interface [amp N v f]
    for all QuEST quantum state operations, derived Clifford+T gates, wire
    permutations, and recursion-free [step]/[multistep] inversion lemmas.

    All proofs work for arbitrary register dimension [N] and arbitrary distinct
    wire indices [< N] (including both [c < t] and [t < c] for [UCNOT]).
*)

From SQIR Require Import SQIR UnitaryOps.
Require Import Reals Nat Bool List Lia String.
Require Import Coq.Logic.Classical_Prop.
Require Import Coq.Logic.ProofIrrelevance.
Require Import Coq.Program.Equality.
Require Import Automation FMap header Primitives Process.
Require Import FunctionalCorrectnessHelpers StateSpecHelpers CorrectnessSpecs.

Local Open Scope nat_scope.


(** ** 1. Basic Bit-Vector Arithmetic *)

Definition b2n (b : bool) : nat := if b then 1 else 0.

Definition upd_bit (f : nat -> bool) (i : nat) (b : bool) : nat -> bool :=
  fun k => if k =? i then b else f k.

Definition ins_bit (i : nat) (b : bool) (f : nat -> bool) : nat -> bool :=
  fun k => if k <? i then f k else if k =? i then b else f (k - 1).

Definition del_bit (i : nat) (f : nat -> bool) : nat -> bool :=
  fun k => if k <? i then f k else f (k + 1).

Lemma upd_bit_eq : forall f i b, upd_bit f i b i = b.
Proof. intros; unfold upd_bit; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma upd_bit_neq : forall f i b k, k <> i -> upd_bit f i b k = f k.
Proof. intros; unfold upd_bit; destruct (k =? i) eqn:E; [apply Nat.eqb_eq in E; contradiction|reflexivity]. Qed.

Lemma upd_bit_twice : forall f i b1 b2,
  forall k, upd_bit (upd_bit f i b1) i b2 k = upd_bit f i b2 k.
Proof. intros; unfold upd_bit; destruct (k =? i); reflexivity. Qed.

Lemma upd_bit_comm : forall f i j bi bj,
  i <> j -> forall k, upd_bit (upd_bit f i bi) j bj k = upd_bit (upd_bit f j bj) i bi k.
Proof.
  intros f i j bi bj Hij k; unfold upd_bit.
  destruct (k =? j) eqn:Hj, (k =? i) eqn:Hi; auto.
  apply Nat.eqb_eq in Hj; apply Nat.eqb_eq in Hi; congruence.
Qed.

Lemma ins_bit_lt : forall i b f k, k < i -> ins_bit i b f k = f k.
Proof. intros; unfold ins_bit; destruct (k <? i) eqn:E; [reflexivity|apply Nat.ltb_ge in E; lia]. Qed.

Lemma ins_bit_eq : forall i b f, ins_bit i b f i = b.
Proof. intros; unfold ins_bit; rewrite Nat.ltb_irrefl, Nat.eqb_refl; reflexivity. Qed.

Lemma ins_bit_gt : forall i b f k, i < k -> ins_bit i b f k = f (k - 1).
Proof.
  intros; unfold ins_bit.
  destruct (k <? i) eqn:E1; [apply Nat.ltb_lt in E1; lia|].
  destruct (k =? i) eqn:E2; [apply Nat.eqb_eq in E2; lia|reflexivity].
Qed.

Lemma del_bit_ins_bit : forall i b f k, del_bit i (ins_bit i b f) k = f k.
Proof.
  intros i b f k; unfold del_bit, ins_bit.
  destruct (k <? i) eqn:E1.
  - reflexivity.
  - apply Nat.ltb_ge in E1.
    destruct (k + 1 <? i) eqn:E2; [apply Nat.ltb_lt in E2; lia|].
    destruct (k + 1 =? i) eqn:E3; [apply Nat.eqb_eq in E3; lia|].
    f_equal; lia.
Qed.

Lemma ins_bit_del_bit : forall i f k, ins_bit i (f i) (del_bit i f) k = f k.
Proof.
  intros i f k; unfold ins_bit, del_bit.
  destruct (k <? i) eqn:E1.
  - reflexivity.
  - apply Nat.ltb_ge in E1.
    destruct (k =? i) eqn:E2.
    + apply Nat.eqb_eq in E2; subst; reflexivity.
    + apply Nat.eqb_neq in E2.
      destruct (k - 1 <? i) eqn:E3; [apply Nat.ltb_lt in E3; lia|].
      f_equal; lia.
Qed.

Lemma bits_to_nat_0 : forall f, bits_to_nat 0 f = 0.
Proof. reflexivity. Qed.

Lemma bits_to_nat_S : forall n f,
  bits_to_nat (S n) f = 2 * bits_to_nat n f + b2n (f n).
Proof. reflexivity. Qed.

Lemma bits_to_nat_lt : forall N f, bits_to_nat N f < 2 ^ N.
Proof.
  induction N as [|n IH]; intro f.
  - simpl; lia.
  - rewrite bits_to_nat_S. specialize (IH f).
    unfold b2n; destruct (f n); simpl; lia.
Qed.

Lemma bits_to_nat_ext : forall N f g,
  (forall k, k < N -> f k = g k) -> bits_to_nat N f = bits_to_nat N g.
Proof.
  induction N as [|n IH]; intros f g Heq; [reflexivity|].
  rewrite !bits_to_nat_S.
  rewrite (IH f g) by (intros; apply Heq; lia).
  rewrite (Heq n) by lia.
  reflexivity.
Qed.

Lemma bits_to_nat_div2 : forall n f,
  bits_to_nat (S n) f / 2 = bits_to_nat n f.
Proof.
  intros n f; rewrite bits_to_nat_S.
  unfold b2n; destruct (f n).
  - replace (2 * bits_to_nat n f + 1) with (1 + bits_to_nat n f * 2) by lia.
    rewrite Nat.div_add by lia; simpl; lia.
  - replace (2 * bits_to_nat n f + 0) with (0 + bits_to_nat n f * 2) by lia.
    rewrite Nat.div_add by lia; simpl; lia.
Qed.

Lemma bits_to_nat_mod2 : forall n f,
  bits_to_nat (S n) f mod 2 = b2n (f n).
Proof.
  intros n f; rewrite bits_to_nat_S.
  unfold b2n; destruct (f n).
  - replace (2 * bits_to_nat n f + 1) with (1 + bits_to_nat n f * 2) by lia.
    rewrite Nat.Div0.mod_add; reflexivity.
  - replace (2 * bits_to_nat n f + 0) with (0 + bits_to_nat n f * 2) by lia.
    rewrite Nat.Div0.mod_add; reflexivity.
Qed.

Lemma bits_to_nat_split : forall a b f,
  bits_to_nat (a + b) f = bits_to_nat a f * 2 ^ b + bits_to_nat b (fun k => f (a + k)).
Proof.
  intros a b; revert a.
  induction b as [|b IH]; intros a f.
  - rewrite Nat.add_0_r, Nat.pow_0_r, bits_to_nat_0; lia.
  - replace (a + S b) with (S (a + b)) by lia.
    rewrite !bits_to_nat_S.
    rewrite (IH a f).
    simpl (2 ^ S b).
    lia.
Qed.

Lemma bits_to_nat_split3 : forall a k b f,
  bits_to_nat (a + k + b) f =
    (bits_to_nat a f * 2 ^ k + bits_to_nat k (fun j => f (a + j)%nat)) * 2 ^ b +
    bits_to_nat b (fun j => f (a + k + j)%nat).
Proof.
  intros a k b f.
  rewrite bits_to_nat_split.
  rewrite (bits_to_nat_split a k f).
  reflexivity.
Qed.

Lemma testbit_bits_to_nat_S : forall n f j,
  Nat.testbit (bits_to_nat (S n) f) j =
    match j with
    | 0 => f n
    | S j' => Nat.testbit (bits_to_nat n f) j'
    end.
Proof.
  intros n f j.
  rewrite bits_to_nat_S.
  destruct j as [|j'].
  - unfold b2n; destruct (f n).
    + apply Nat.testbit_odd_0.
    + rewrite Nat.add_0_r; apply Nat.testbit_even_0.
  - unfold b2n; destruct (f n).
    + apply Nat.testbit_odd_succ; lia.
    + rewrite Nat.add_0_r; apply Nat.testbit_even_succ; lia.
Qed.

Lemma bit_at_bits_to_nat : forall N f k,
  k < N -> bit_at N (bits_to_nat N f) k = f k.
Proof.
  unfold bit_at.
  induction N as [|n IH]; intros f k Hk; [lia|].
  rewrite testbit_bits_to_nat_S.
  destruct (Nat.eq_dec k n) as [->|Hneq].
  - replace (S n - 1 - n) with 0 by lia; reflexivity.
  - assert (Hlt : k < n) by lia.
    replace (S n - 1 - k) with (S (n - 1 - k)) by lia.
    apply IH; exact Hlt.
Qed.

Lemma bits_to_nat_inj : forall N f g,
  bits_to_nat N f = bits_to_nat N g -> forall k, k < N -> f k = g k.
Proof.
  intros N f g Heq k Hk.
  rewrite <- (bit_at_bits_to_nat N f k Hk).
  rewrite <- (bit_at_bits_to_nat N g k Hk).
  rewrite Heq; reflexivity.
Qed.

Lemma testbit_S_div2 : forall r j,
  Nat.testbit r (S j) = Nat.testbit (r / 2) j.
Proof. intros; rewrite (Nat.div2_odd r) at 1; rewrite Nat.testbit_succ_r, Nat.div2_div; reflexivity. Qed.

Lemma bits_to_nat_bit_at : forall N r,
  r < 2 ^ N -> bits_to_nat N (bit_at N r) = r.
Proof.
  induction N as [|n IH]; intros r Hr.
  - simpl in Hr; assert (r = 0) by lia; subst; reflexivity.
  - rewrite bits_to_nat_S.
    assert (Hdiv : r / 2 < 2 ^ n).
    { apply Nat.Div0.div_lt_upper_bound; simpl in Hr; lia. }
    assert (Heq : bits_to_nat n (bit_at (S n) r) = bits_to_nat n (bit_at n (r / 2))).
    { apply bits_to_nat_ext; intros k Hk; unfold bit_at.
      replace (S n - 1 - k) with (S (n - 1 - k)) by lia.
      apply testbit_S_div2. }
    rewrite Heq, (IH (r / 2) Hdiv).
    unfold bit_at; replace (S n - 1 - n) with 0 by lia.
    rewrite <- Nat.div2_div.
    rewrite (Nat.div2_odd r) at 2.
    rewrite Nat.testbit_0_r.
    rewrite (Nat.div2_odd r) at 3.
    unfold b2n, Nat.b2n; destruct (Nat.odd r); lia.
Qed.

Lemma bits_to_nat_pow_2_1 : forall f,
  bits_to_nat 1 f = b2n (f 0).
Proof. intros; unfold bits_to_nat, b2n; simpl; destruct (f 0); lia. Qed.

Lemma bits_to_nat_ins_bit : forall n i b f,
  i <= n ->
  bits_to_nat (S n) (ins_bit i b f) =
    (bits_to_nat i f * 2 + b2n b) * 2 ^ (n - i) +
    bits_to_nat (n - i) (fun j => f (i + j)).
Proof.
  intros n i b f Hi.
  replace (S n) with (i + 1 + (n - i)) by lia.
  rewrite bits_to_nat_split3.
  f_equal.
  - f_equal.
    rewrite Nat.pow_1_r; f_equal.
    + f_equal; apply bits_to_nat_ext; intros j Hj; apply ins_bit_lt; exact Hj.
    + rewrite bits_to_nat_pow_2_1, Nat.add_0_r, ins_bit_eq; reflexivity.
  - apply bits_to_nat_ext; intros j Hj.
    rewrite ins_bit_gt by lia.
    f_equal; lia.
Qed.

Lemma bits_to_nat_del_bit : forall n i f,
  i <= n ->
  bits_to_nat n (del_bit i f) =
    bits_to_nat i f * 2 ^ (n - i) +
    bits_to_nat (n - i) (fun j => f (i + 1 + j)%nat).
Proof.
  intros n i f Hi.
  replace n with (i + (n - i)) at 1 by lia.
  rewrite bits_to_nat_split.
  f_equal.
  - f_equal; apply bits_to_nat_ext; intros j Hj.
    unfold del_bit; destruct (j <? i) eqn:E; [reflexivity|apply Nat.ltb_ge in E; lia].
  - apply bits_to_nat_ext; intros j Hj.
    unfold del_bit; destruct (i + j <? i) eqn:E; [apply Nat.ltb_lt in E; lia|].
    f_equal; lia.
Qed.

Lemma pow_split3 : forall a k b,
  2 ^ (a + k + b) = 2 ^ a * 2 ^ k * 2 ^ b.
Proof. intros; rewrite !Nat.pow_add_r; reflexivity. Qed.

Lemma div_mod_split3 : forall a k b f,
  let r := bits_to_nat (a + k + b) f in
  r / 2 ^ b = bits_to_nat a f * 2 ^ k + bits_to_nat k (fun j => f (a + j)%nat) /\
  r mod 2 ^ b = bits_to_nat b (fun j => f (a + k + j)%nat) /\
  (r / 2 ^ b) / 2 ^ k = bits_to_nat a f /\
  (r / 2 ^ b) mod 2 ^ k = bits_to_nat k (fun j => f (a + j)%nat).
Proof.
  intros a k b f r.
  assert (Hb_pos : 0 < 2 ^ b) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  assert (Hk_pos : 0 < 2 ^ k) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  assert (Hb_lt : bits_to_nat b (fun j => f (a + k + j)%nat) < 2 ^ b) by apply bits_to_nat_lt.
  assert (Hk_lt : bits_to_nat k (fun j => f (a + j)%nat) < 2 ^ k) by apply bits_to_nat_lt.
  assert (Hr : r = bits_to_nat b (fun j => f (a + k + j)%nat) +
                   (bits_to_nat a f * 2 ^ k + bits_to_nat k (fun j => f (a + j)%nat)) * 2 ^ b).
  { unfold r; rewrite bits_to_nat_split3; lia. }
  assert (Hdiv_b : r / 2 ^ b = bits_to_nat a f * 2 ^ k + bits_to_nat k (fun j => f (a + j)%nat)).
  { rewrite Hr, Nat.div_add by lia; rewrite Nat.div_small by exact Hb_lt; lia. }
  assert (Hmod_b : r mod 2 ^ b = bits_to_nat b (fun j => f (a + k + j)%nat)).
  { rewrite Hr, Nat.Div0.mod_add; rewrite Nat.mod_small by exact Hb_lt; reflexivity. }
  assert (Hsplit_k : bits_to_nat a f * 2 ^ k + bits_to_nat k (fun j => f (a + j)%nat) =
                     bits_to_nat k (fun j => f (a + j)%nat) + bits_to_nat a f * 2 ^ k) by lia.
  repeat split; try assumption.
  - rewrite Hdiv_b, Hsplit_k, Nat.div_add by lia; rewrite Nat.div_small by exact Hk_lt; lia.
  - rewrite Hdiv_b, Hsplit_k, Nat.Div0.mod_add; rewrite Nat.mod_small by exact Hk_lt; reflexivity.
Qed.


(** ** 2. Amplitude Accessor and [ray_equiv] Helpers *)

Local Open Scope C_scope.

Definition amp (N : nat) (v : state_vector N) (f : nat -> bool) : Complex.C :=
  v (bits_to_nat N f) 0%nat.

Lemma amp_ext : forall N v f g,
  (forall k, (k < N)%nat -> f k = g k) -> amp N v f = amp N v g.
Proof.
  intros; unfold amp; rewrite (bits_to_nat_ext N f g); auto.
Qed.

Lemma amp_transport_state_vector : forall n m (Hnm : n = m) v f,
  amp m (transport_state_vector Hnm v) f = amp n v f.
Proof.
  intros n m Hnm v f; destruct Hnm; reflexivity.
Qed.

Lemma wf_state_vector_of_amp : forall N (v w : state_vector N),
  @WF_Matrix (2 ^ N) 1 v ->
  @WF_Matrix (2 ^ N) 1 w ->
  (forall f, amp N v f = amp N w f) ->
  v = w.
Proof.
  intros N v w Hv Hw Hamp.
  apply (@mat_equiv_eq (2 ^ N) 1); [exact Hv|exact Hw|].
  intros r c Hr Hc.
  assert (c = 0%nat) by lia; subst c.
  rewrite <- (bits_to_nat_bit_at N r Hr).
  apply Hamp.
Qed.

Lemma ray_equiv_of_amp : forall N (v w : state_vector N) (c : Complex.C),
  @WF_Matrix (2 ^ N) 1 v ->
  @WF_Matrix (2 ^ N) 1 w ->
  c <> C0 ->
  (forall f, amp N v f = c * amp N w f) ->
  @ray_equiv (2 ^ N) 1 v w.
Proof.
  intros N v w c Hv Hw Hc Hamp.
  exists c; split; [exact Hc|].
  apply (@mat_equiv_eq (2 ^ N) 1); [exact Hv|apply WF_scale; exact Hw|].
  intros r col Hr Hcol.
  assert (col = 0%nat) by lia; subst col.
  unfold scale.
  rewrite <- (bits_to_nat_bit_at N r Hr).
  apply Hamp.
Qed.

Lemma ray_equiv_amp_exists : forall N (v w : state_vector N),
  @ray_equiv (2 ^ N) 1 v w ->
  exists c : Complex.C, c <> C0 /\ forall f, amp N v f = c * amp N w f.
Proof.
  intros N v w [c [Hc Heq]].
  exists c; split; [exact Hc|].
  intro f; unfold amp; rewrite Heq; reflexivity.
Qed.

Lemma amp_scale : forall N c v f,
  amp N (c .* v) f = c * amp N v f.
Proof. reflexivity. Qed.

Lemma amp_perm_vec : forall N dst_of v f,
  (forall i, (i < N)%nat -> (dst_of i < N)%nat) ->
  amp N (perm_vec dst_of v) f = amp N v (fun i => f (dst_of i)).
Proof.
  intros N dst_of v f Hbd; unfold amp, perm_vec.
  pose proof (bits_to_nat_lt N f) as Hlt.
  assert (Htb : (bits_to_nat N f <? 2 ^ N)%nat = true) by (apply Nat.ltb_lt; exact Hlt).
  rewrite Htb; simpl.
  f_equal.
  apply bits_to_nat_ext; intros i Hi.
  apply bit_at_bits_to_nat; apply Hbd; exact Hi.
Qed.

Lemma perm_vec_wf : forall N dst_of (v : state_vector N),
  @WF_Matrix (2 ^ N) 1 (perm_vec dst_of v).
Proof.
  intros N dst_of v r c Hrc; unfold perm_vec.
  destruct Hrc as [Hr|Hc].
  - assert (E : (r <? 2 ^ N)%nat = false) by (apply Nat.ltb_ge; exact Hr).
    rewrite E; reflexivity.
  - assert (E : (c =? 0)%nat = false) by (apply Nat.eqb_neq; lia).
    rewrite E, andb_false_r; reflexivity.
Qed.

Lemma perm_vec_id : forall N (v : state_vector N),
  @WF_Matrix (2 ^ N) 1 v ->
  perm_vec (fun i => i) v = v.
Proof.
  intros N v Hv.
  apply wf_state_vector_of_amp; [apply perm_vec_wf|exact Hv|].
  intro f; apply amp_perm_vec; auto.
Qed.

Lemma perm_vec_comp : forall N f g (v : state_vector N),
  (forall i, (i < N)%nat -> (f i < N)%nat) ->
  (forall i, (i < N)%nat -> (g i < N)%nat) ->
  perm_vec f (perm_vec g v) = perm_vec (fun i => f (g i)) v.
Proof.
  intros N f g v Hf Hg.
  apply wf_state_vector_of_amp; [apply perm_vec_wf|apply perm_vec_wf|].
  intro h.
  rewrite (amp_perm_vec N f _ h Hf).
  rewrite (amp_perm_vec N g _ _ Hg).
  rewrite (amp_perm_vec N (fun i => f (g i)) _ h) by (intros; auto).
  reflexivity.
Qed.

Lemma perm_vec_ray_equiv : forall N dst_of (v w : state_vector N),
  @ray_equiv (2 ^ N) 1 v w ->
  @ray_equiv (2 ^ N) 1 (perm_vec dst_of v) (perm_vec dst_of w).
Proof.
  intros N dst_of v w [c [Hc Heq]].
  exists c; split; [exact Hc|].
  apply (@mat_equiv_eq (2 ^ N) 1); [apply perm_vec_wf|apply WF_scale; apply perm_vec_wf|].
  intros r col Hr Hcol; unfold perm_vec, scale.
  assert (Htb : (r <? 2 ^ N)%nat = true) by (apply Nat.ltb_lt; exact Hr).
  assert (Hcb : (col =? 0)%nat = true) by (apply Nat.eqb_eq; lia).
  rewrite Htb, Hcb; simpl.
  rewrite Heq; reflexivity.
Qed.

Lemma kron_right_vec_wf : forall n (v : state_vector n) (q : state_vector 1),
  @WF_Matrix (2 ^ (S n)) 1 (@kron_right_vec n v q).
Proof.
  intros n v q r c Hrc; unfold kron_right_vec.
  destruct Hrc as [Hr|Hc].
  - assert (E : (r <? 2 ^ (S n))%nat = false) by (apply Nat.ltb_ge; exact Hr).
    rewrite E; reflexivity.
  - assert (E : (c =? 0)%nat = false) by (apply Nat.eqb_neq; lia).
    rewrite E, andb_false_r; reflexivity.
Qed.

Lemma amp_kron_right_vec : forall n v q f,
  amp (S n) (@kron_right_vec n v q) f = amp n v f * q (b2n (f n)) 0%nat.
Proof.
  intros n v q f; unfold amp, kron_right_vec.
  rewrite (proj2 (Nat.ltb_lt _ _) (bits_to_nat_lt (S n) f)); cbn [andb Nat.eqb].
  rewrite bits_to_nat_div2, bits_to_nat_mod2.
  reflexivity.
Qed.

Lemma amp_kron_ket0 : forall n (v : state_vector n) f,
  (@kron (2 ^ n) 1 2 1 v ∣0⟩) (bits_to_nat (S n) f) 0%nat =
    if f n then C0 else amp n v f.
Proof.
  intros n v f; unfold kron, amp, qubit0.
  rewrite bits_to_nat_div2, bits_to_nat_mod2.
  simpl (0 / 1)%nat; simpl (0 mod 1)%nat.
  unfold b2n; destruct (f n); simpl; lca.
Qed.

Lemma amp_kron_ket0_factor : forall n (v : state_vector n) f,
  (@kron (2 ^ n) 1 2 1 v ∣0⟩) (bits_to_nat (S n) f) 0%nat =
    amp n v f * ∣0⟩ (b2n (f n)) 0%nat.
Proof.
  intros n v f; rewrite amp_kron_ket0.
  unfold qubit0, b2n; destruct (f n); simpl; lca.
Qed.

Lemma WF_transport_state_vector : forall n m (Hnm : n = m) (v : state_vector n),
  @WF_Matrix (2 ^ n) 1 v -> @WF_Matrix (2 ^ m) 1 (transport_state_vector Hnm v).
Proof. intros n m Hnm v Hv; destruct Hnm; exact Hv. Qed.

Lemma amp_append_qubits_vec_wf : forall n (v : state_vector n) qs,
  @WF_Matrix (2 ^ n) 1 v ->
  (forall q, In q qs -> @WF_Matrix 2 1 q) ->
  @WF_Matrix (2 ^ (n + Datatypes.length qs)) 1 (append_qubits_vec v qs).
Proof.
  intros n v qs; revert n v.
  induction qs as [|q qs IH]; intros n v Hv Hqs; simpl.
  - apply WF_transport_state_vector; exact Hv.
  - apply WF_transport_state_vector.
    exact (IH (S n) (kron_right_vec v q) (kron_right_vec_wf n v q) (fun q0 H0 => Hqs q0 (or_intror H0))).
Qed.

Lemma amp_append_qubits_vec_cons : forall n v q qs f,
  amp (n + S (Datatypes.length qs)) (append_qubits_vec v (q :: qs)) f =
    amp (S n + Datatypes.length qs) (append_qubits_vec (kron_right_vec v q) qs) f.
Proof.
  intros; simpl; apply amp_transport_state_vector.
Qed.

Lemma amp_append_qubits_vec_nil : forall n v f,
  amp (n + 0) (append_qubits_vec v nil) f = amp n v f.
Proof.
  intros; simpl; apply amp_transport_state_vector.
Qed.


(** ** 3. Generic Tensor-Padding Matrix Application on [amp] *)

Lemma big_sum_C_0 : forall (n : nat) (g : nat -> Complex.C),
  (forall i, (i < n)%nat -> g i = C0) -> big_sum g n = C0.
Proof.
  intros n g Hg; induction n as [|n IH]; simpl; [lca|].
  rewrite (Hg n) by lia.
  rewrite IH by (intros; apply Hg; lia).
  lca.
Qed.

Lemma big_sum_C_unique : forall (n : nat) (g : nat -> Complex.C) (k : nat),
  (k < n)%nat ->
  (forall i, (i < n)%nat -> i <> k -> g i = C0) ->
  big_sum g n = g k.
Proof.
  intros n g k Hk Hother; induction n as [|n IH]; [lia|].
  simpl.
  destruct (Nat.eq_dec n k) as [->|Hneq].
  - rewrite big_sum_C_0 by (intros; apply Hother; lia). lca.
  - rewrite (Hother n) by lia.
    rewrite (IH ltac:(lia)) by (intros; apply Hother; lia).
    lca.
Qed.

Lemma big_sum_C_pair : forall (n : nat) (g : nat -> Complex.C) (k0 k1 : nat),
  (k0 < n)%nat -> (k1 < n)%nat -> k0 <> k1 ->
  (forall i, (i < n)%nat -> i <> k0 -> i <> k1 -> g i = C0) ->
  big_sum g n = g k0 + g k1.
Proof.
  intros n g k0 k1 H0 H1 Hneq Hother.
  induction n as [|n IH]; [lia|].
  simpl.
  destruct (Nat.eq_dec n k0) as [->|Hn0].
  - rewrite (big_sum_C_unique k0 g k1) by (intros; try lia; apply Hother; lia). lca.
  - destruct (Nat.eq_dec n k1) as [->|Hn1].
    + rewrite (big_sum_C_unique k1 g k0) by (intros; try lia; apply Hother; lia). lca.
    + rewrite (Hother n) by lia.
      rewrite (IH ltac:(lia) ltac:(lia)) by (intros; apply Hother; lia).
      lca.
Qed.

Lemma pad_u_mul_amp : forall N i (A : Square 2) (v : state_vector N) g,
  (i < N)%nat ->
  amp N (pad_u N i A × v) g =
    A (b2n (g i)) 0%nat * amp N v (upd_bit g i false) +
    A (b2n (g i)) 1%nat * amp N v (upd_bit g i true).
Proof.
  intros N i A v g Hi.
  unfold amp, Mmult, pad_u, pad.
  assert (Hle : (i + 1 <=? N)%nat = true) by (apply Nat.leb_le; lia).
  rewrite Hle.
  set (a := i). set (b := (N - (i + 1))%nat).
  assert (Hdim : N = (a + 1 + b)%nat) by (unfold a, b; lia).
  set (k0 := bits_to_nat N (upd_bit g i false)).
  set (k1 := bits_to_nat N (upd_bit g i true)).
  assert (Hk0_lt : (k0 < 2 ^ N)%nat) by apply bits_to_nat_lt.
  assert (Hk1_lt : (k1 < 2 ^ N)%nat) by apply bits_to_nat_lt.
  assert (Hk_neq : k0 <> k1).
  { intro Heq.
    pose proof (bits_to_nat_inj N (upd_bit g i false) (upd_bit g i true) Heq i Hi) as Hbad.
    rewrite !upd_bit_eq in Hbad; discriminate. }
  assert (Hentry : forall col, (col < 2 ^ N)%nat ->
    let f := bit_at N col in
    ((I (2 ^ a) ⊗ A ⊗ I (2 ^ b)) (bits_to_nat N g) col) =
      if (bits_to_nat a g =? bits_to_nat a f)%nat &&
         (bits_to_nat b (fun j => g (a + 1 + j)%nat) =? bits_to_nat b (fun j => f (a + 1 + j)))%nat
      then A (b2n (g i)) (b2n (f i))
      else C0).
  {
    intros col Hcol f.
    assert (Hcol_eq : col = bits_to_nat N f) by (symmetry; apply bits_to_nat_bit_at; exact Hcol).
    rewrite Hcol_eq.
    unfold kron, I.
    replace N with (a + 1 + b)%nat by exact (eq_sym Hdim).
    pose proof (div_mod_split3 a 1 b g) as [Hdg [Hmg [Hdga Hmga]]].
    pose proof (div_mod_split3 a 1 b f) as [Hdf [Hmf [Hdfa Hmfa]]].
    rewrite Nat.pow_1_r in Hdg, Hdga, Hmga, Hdf, Hdfa, Hmfa.
    rewrite Hdga, Hmga, Hdfa, Hmfa, Hmg, Hmf.
    rewrite !bits_to_nat_pow_2_1, !Nat.add_0_r.
    assert (Hlt_a : (bits_to_nat a g <? 2 ^ a)%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
    assert (Hlt_b : (bits_to_nat b (fun j => g (a + 1 + j)%nat) <? 2 ^ b)%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
    rewrite Hlt_a, Hlt_b.
    destruct (bits_to_nat a g =? bits_to_nat a f)%nat eqn:Ea;
    destruct (bits_to_nat b (fun j => g (a + 1 + j)%nat) =? bits_to_nat b (fun j => f (a + 1 + j)))%nat eqn:Eb;
    simpl; unfold a; lca.
  }
  assert (Hstep_val : forall j, (j < 2 ^ N)%nat -> j <> k0 -> j <> k1 -> ((I (2 ^ a) ⊗ A ⊗ I (2 ^ b)) (bits_to_nat N g) j * v j 0%nat = C0)).
  {
    intros j Hj Hn0 Hn1.
    assert (Hval := Hentry j Hj); simpl in Hval.
    set (f := bit_at N j) in *.
    destruct ((bits_to_nat a g =? bits_to_nat a f)%nat &&
              (bits_to_nat b (fun j0 => g (a + 1 + j0)%nat) =?
               bits_to_nat b (fun j0 => f (a + 1 + j0)%nat))%nat) eqn:E.
    - exfalso.
      apply andb_true_iff in E as [Ea Eb].
      apply Nat.eqb_eq in Ea; apply Nat.eqb_eq in Eb.
      assert (Hsame_out : forall m, (m < N)%nat -> m <> i -> f m = g m).
      { intros m Hm Hmi.
        destruct (Nat.lt_ge_cases m i) as [Hlt|Hge].
        - symmetry; eapply bits_to_nat_inj; eauto.
        - assert (Hgt : (i < m)%nat) by lia.
          set (off := (m - (a + 1))%nat).
          assert (Hoff_lt : (off < b)%nat) by (unfold off, a, b; lia).
          assert (Hm_eq : (a + 1 + off = m)%nat) by (unfold off, a; lia).
          rewrite <- Hm_eq.
          symmetry; exact (bits_to_nat_inj b _ _ Eb off Hoff_lt). }
      assert (Hfj_eq : j = if f i then k1 else k0).
      { rewrite <- (bits_to_nat_bit_at N j Hj).
        destruct (f i) eqn:Hfi; apply bits_to_nat_ext; intros m Hm;
        destruct (Nat.eq_dec m i) as [->|Hmi];
        try (rewrite upd_bit_eq; exact Hfi);
        try (rewrite upd_bit_neq by exact Hmi; apply Hsame_out; assumption). }
      destruct (f i); contradiction.
    - rewrite Hval; lca.
  }
  etransitivity; [exact (big_sum_C_pair (2 ^ N) _ k0 k1 Hk0_lt Hk1_lt Hk_neq Hstep_val)|].
  assert (Heval_k : forall bv, let kb := bits_to_nat N (upd_bit g i bv) in ((I (2 ^ a) ⊗ A ⊗ I (2 ^ b)) (bits_to_nat N g) kb * v kb 0%nat = A (b2n (g i)) (b2n bv) * amp N v (upd_bit g i bv))).
  {
    intro bv; simpl.
    assert (Hkb_lt : (bits_to_nat N (upd_bit g i bv) < 2 ^ N)%nat) by apply bits_to_nat_lt.
    assert (Hval := Hentry (bits_to_nat N (upd_bit g i bv)) Hkb_lt); simpl in Hval.
    assert (Hext_f : forall m, (m < N)%nat ->
      bit_at N (bits_to_nat N (upd_bit g i bv)) m = upd_bit g i bv m)
      by (intros; apply bit_at_bits_to_nat; assumption).
    assert (Ea : bits_to_nat a g = bits_to_nat a (bit_at N (bits_to_nat N (upd_bit g i bv)))).
    { apply bits_to_nat_ext; intros m Hm.
      rewrite Hext_f by lia; rewrite upd_bit_neq by (unfold a in Hm; lia); reflexivity. }
    assert (Eb : bits_to_nat b (fun j => g (a + 1 + j)%nat) =
                 bits_to_nat b (fun j => bit_at N (bits_to_nat N (upd_bit g i bv)) (a + 1 + j)%nat)).
    { apply bits_to_nat_ext; intros m Hm.
      rewrite Hext_f by (unfold a, b in *; lia); rewrite upd_bit_neq by (unfold a; lia); reflexivity. }
    rewrite Hval, (proj2 (Nat.eqb_eq _ _) Ea), (proj2 (Nat.eqb_eq _ _) Eb); simpl.
    rewrite Hext_f by exact Hi; rewrite upd_bit_eq.
    reflexivity.
  }
  unfold k0, k1.
  rewrite (Heval_k false), (Heval_k true).
  reflexivity.
Qed.

Lemma braket0_entry : forall x y,
  (x < 2)%nat -> (y < 2)%nat ->
  (∣0⟩⟨0∣) x y = if (x =? 0)%nat && (y =? 0)%nat then Complex.C1 else C0.
Proof.
  intros x y Hx Hy; unfold Mmult, adjoint, qubit0.
  destruct x as [|[|x]], y as [|[|y]]; try lia; simpl; lca.
Qed.

Lemma braket1_entry : forall x y,
  (x < 2)%nat -> (y < 2)%nat ->
  (∣1⟩⟨1∣) x y = if (x =? 1)%nat && (y =? 1)%nat then Complex.C1 else C0.
Proof.
  intros x y Hx Hy; unfold Mmult, adjoint, qubit1.
  destruct x as [|[|x]], y as [|[|y]]; try lia; simpl; lca.
Qed.

Lemma bra_bit_entry : forall (b : bool) r c,
  (r < 1)%nat -> (c < 2)%nat ->
  bra (if b then 1%nat else 0%nat) r c = if (c =? b2n b)%nat then Complex.C1 else C0.
Proof.
  intros b r c Hr Hc; unfold bra, adjoint, ket, qubit0, qubit1.
  destruct b, r as [|r], c as [|[|c]]; try lia; simpl; lca.
Qed.

Lemma amp_upd_self : forall N v g i,
  amp N v (upd_bit g i (g i)) = amp N v g.
Proof.
  intros N v g i; apply amp_ext; intros k _; unfold upd_bit.
  destruct (k =? i)%nat eqn:E; [apply Nat.eqb_eq in E; subst|]; reflexivity.
Qed.

Lemma amp_upd_twice : forall N v g i b1 b2,
  amp N v (upd_bit (upd_bit g i b1) i b2) = amp N v (upd_bit g i b2).
Proof.
  intros N v g i b1 b2; apply amp_ext; intros k _; apply upd_bit_twice.
Qed.

Lemma pad_ctrl_cnot_mul_amp : forall N c t (v : state_vector N) g,
  (c < N)%nat -> (t < N)%nat -> c <> t ->
  amp N (pad_ctrl N c t σx × v) g =
    amp N v (if g c then upd_bit g t (negb (g t)) else g).
Proof.
  intros N c t v g Hc Ht Hct.
  set (g' := if g c then upd_bit g t (negb (g t)) else g).
  assert (Hg'_lt : (bits_to_nat N g' < 2 ^ N)%nat) by apply bits_to_nat_lt.
  unfold amp, Mmult, pad_ctrl.
  destruct (Nat.lt_ge_cases c t) as [Hlt|Hge].
  - (* Case c < t *)
    rewrite (proj2 (Nat.ltb_lt _ _) Hlt).
    unfold pad.
    set (gap := (t - c - 1)%nat).
    assert (Hle : (c + (1 + gap + 1) <=? N)%nat = true) by (apply Nat.leb_le; unfold gap; lia).
    rewrite Hle.
    set (a := c). set (k := (1 + gap + 1)%nat). set (b := (N - (c + k))%nat).
    assert (Hdim : N = (a + k + b)%nat) by (unfold a, k, b, gap; lia).
    assert (Hentry : forall col, (col < 2 ^ N)%nat ->
      (@kron (2 ^ a * 2 ^ k) (2 ^ a * 2 ^ k) (2 ^ b) (2 ^ b)
        (@kron (2 ^ a) (2 ^ a) (2 ^ k) (2 ^ k) (I (2 ^ a))
          (∣1⟩⟨1∣ ⊗ I (2 ^ gap) ⊗ σx .+ ∣0⟩⟨0∣ ⊗ I (2 ^ gap) ⊗ I 2))
        (I (2 ^ b))) (bits_to_nat N g) col =
      if (col =? bits_to_nat N g')%nat then Complex.C1 else C0).
    {
      intros col Hcol.
      set (f := bit_at N col).
      assert (Hcol_eq : col = bits_to_nat N f) by (symmetry; apply bits_to_nat_bit_at; exact Hcol).
      rewrite Hcol_eq.
      unfold kron, I, Mplus, σx.
      replace N with (a + k + b)%nat by exact (eq_sym Hdim).
      pose proof (div_mod_split3 a k b g) as [Hdg [Hmg [Hdga Hmga]]].
      pose proof (div_mod_split3 a k b f) as [Hdf [Hmf [Hdfa Hmfa]]].
      assert (Hsplit_k_g : bits_to_nat k (fun j => g (a + j)%nat) =
        ((b2n (g c) * 2 ^ gap + bits_to_nat gap (fun j => g (c + 1 + j)%nat)) * 2 + b2n (g t))%nat).
      { unfold k, a.
        rewrite bits_to_nat_split3, !bits_to_nat_pow_2_1, Nat.add_0_r, Nat.pow_1_r.
        f_equal; [f_equal; f_equal; apply bits_to_nat_ext; intros j Hj; f_equal; lia | f_equal; f_equal; unfold gap; lia]. }
      assert (Hsplit_k_f : bits_to_nat k (fun j => f (a + j)%nat) =
        ((b2n (f c) * 2 ^ gap + bits_to_nat gap (fun j => f (c + 1 + j)%nat)) * 2 + b2n (f t))%nat).
      { unfold k, a.
        rewrite bits_to_nat_split3, !bits_to_nat_pow_2_1, Nat.add_0_r, Nat.pow_1_r.
        f_equal; [f_equal; f_equal; apply bits_to_nat_ext; intros j Hj; f_equal; lia | f_equal; f_equal; unfold gap; lia]. }
      rewrite Hdga, Hmga, Hdfa, Hmfa, Hmg, Hmf, Hsplit_k_g, Hsplit_k_f.
      assert (Hdiv_inner : forall (bc : bool) (mg : nat) (bt : bool), (mg < 2 ^ gap)%nat -> let x := ((b2n bc * 2 ^ gap + mg) * 2 + b2n bt)%nat in (x / 2 = (b2n bc * 2 ^ gap + mg) /\ x mod 2 = b2n bt /\ (x / 2) / 2 ^ gap = b2n bc /\ (x / 2) mod 2 ^ gap = mg)%nat).
      {
        intros bc mg bt Hmg_lt x.
        assert (Hbt_lt : (b2n bt < 2)%nat) by (unfold b2n; destruct bt; lia).
        assert (Hgap_pos : (0 < 2 ^ gap)%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
        assert (Hd2 : (x / 2 = b2n bc * 2 ^ gap + mg)%nat).
        { unfold x; rewrite (Nat.add_comm _ (b2n bt)), Nat.div_add by lia; rewrite Nat.div_small by exact Hbt_lt; lia. }
        assert (Hm2 : (x mod 2 = b2n bt)%nat).
        { unfold x; rewrite (Nat.add_comm _ (b2n bt)), Nat.Div0.mod_add; rewrite Nat.mod_small by exact Hbt_lt; reflexivity. }
        repeat split; try assumption.
        - rewrite Hd2, (Nat.add_comm _ mg), Nat.div_add by lia; rewrite Nat.div_small by exact Hmg_lt; lia.
        - rewrite Hd2, (Nat.add_comm _ mg), Nat.Div0.mod_add; rewrite Nat.mod_small by exact Hmg_lt; reflexivity.
      }
      pose proof (Hdiv_inner (g c) (bits_to_nat gap (fun j => g (c + 1 + j)%nat)) (g t) (bits_to_nat_lt _ _))
        as [Hg2 [Hg2m [Hg3 Hg3m]]].
      pose proof (Hdiv_inner (f c) (bits_to_nat gap (fun j => f (c + 1 + j)%nat)) (f t) (bits_to_nat_lt _ _))
        as [Hf2 [Hf2m [Hf3 Hf3m]]].
      rewrite Hg3, Hg3m, Hf3, Hf3m, Hg2m, Hf2m.
      rewrite !braket1_entry, !braket0_entry by (unfold b2n; destruct (g c), (f c); lia).
      assert (Hlt_a : (bits_to_nat a g <? 2 ^ a)%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
      assert (Hlt_gap : (bits_to_nat gap (fun j => g (c + 1 + j)%nat) <? 2 ^ gap)%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
      assert (Hlt_b : (bits_to_nat b (fun j => g (a + k + j)%nat) <? 2 ^ b)%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
      rewrite Hlt_a, Hlt_gap, Hlt_b.
      assert (Hiff : bits_to_nat N f = bits_to_nat N g' <->
        bits_to_nat a g = bits_to_nat a f /\
        g c = f c /\
        bits_to_nat gap (fun j => g (c + 1 + j)%nat) = bits_to_nat gap (fun j => f (c + 1 + j)%nat) /\
        bits_to_nat b (fun j => g (a + k + j)%nat) = bits_to_nat b (fun j => f (a + k + j)%nat) /\
        f t = (if g c then negb (g t) else g t)).
      {
        split.
        - intro Heq.
          assert (Hpt : forall m, (m < N)%nat -> f m = g' m)
            by (intros m Hm; exact (bits_to_nat_inj N f g' Heq m Hm)).
          assert (Hgc : g c = f c) by (rewrite Hpt by exact Hc; unfold g'; destruct (g c) eqn:Egc; [rewrite upd_bit_neq by exact Hct|]; symmetry; exact Egc).
          repeat split.
          + apply bits_to_nat_ext; intros j Hj; symmetry; rewrite Hpt by (unfold a in *; lia); unfold g'; destruct (g c); [rewrite upd_bit_neq by (unfold a in *; lia)|]; reflexivity.
          + exact Hgc.
          + apply bits_to_nat_ext; intros j Hj; symmetry; rewrite Hpt by (unfold gap in *; lia); unfold g'; destruct (g c); [rewrite upd_bit_neq by (unfold gap in *; lia)|]; reflexivity.
          + apply bits_to_nat_ext; intros j Hj; symmetry; rewrite Hpt by (unfold a, k, b, gap in *; lia); unfold g'; destruct (g c); [rewrite upd_bit_neq by (unfold a, k, b, gap in *; lia)|]; reflexivity.
          + rewrite Hpt by exact Ht; unfold g'; destruct (g c); [rewrite upd_bit_eq|]; reflexivity.
        - intros [Ea [Ec [Egap [Eb Et]]]].
          apply bits_to_nat_ext; intros m Hm.
          destruct (Nat.lt_ge_cases m c) as [H1|H1].
          + symmetry; pose proof (bits_to_nat_inj a g f Ea m H1) as Hm'; rewrite <- Hm'; unfold g'; destruct (g c); [rewrite upd_bit_neq by lia|]; reflexivity.
          + destruct (Nat.eq_dec m c) as [->|H2].
            * rewrite <- Ec; unfold g'; destruct (g c) eqn:Egc; [rewrite upd_bit_neq by exact Hct|]; symmetry; exact Egc.
            * destruct (Nat.lt_ge_cases m t) as [H3|H3].
              -- assert (Hoff : (m - (c + 1) < gap)%nat) by (unfold gap; lia).
                 assert (Hm_eq : (c + 1 + (m - (c + 1)) = m)%nat) by lia.
                 pose proof (bits_to_nat_inj gap _ _ Egap _ Hoff) as Hm'; simpl in Hm'; rewrite Hm_eq in Hm'.
                 rewrite <- Hm'; unfold g'; destruct (g c); [rewrite upd_bit_neq by lia|]; reflexivity.
              -- destruct (Nat.eq_dec m t) as [->|H4].
                 ++ rewrite Et; unfold g'; destruct (g c); [rewrite upd_bit_eq|]; reflexivity.
                 ++ assert (Hoff : (m - (a + k) < b)%nat) by (unfold a, k, b, gap; lia).
                    assert (Hm_eq : (a + k + (m - (a + k)) = m)%nat) by (unfold a, k, gap; lia).
                    pose proof (bits_to_nat_inj b _ _ Eb _ Hoff) as Hm'; simpl in Hm'; rewrite Hm_eq in Hm'.
                    rewrite <- Hm'; unfold g'; destruct (g c); [rewrite upd_bit_neq by lia|]; reflexivity.
      }
      rewrite <- !Hdim.
      destruct (bits_to_nat N f =? bits_to_nat N g')%nat eqn:Eall.
      + apply Nat.eqb_eq in Eall; apply Hiff in Eall as [Ea [Ec [Egap [Eb Et]]]].
        rewrite (proj2 (Nat.eqb_eq _ _) Ea), (proj2 (Nat.eqb_eq _ _) Egap), (proj2 (Nat.eqb_eq _ _) Eb), <- Ec, Et.
        destruct (g c), (g t); simpl; lca.
      + apply Nat.eqb_neq in Eall.
        destruct (bits_to_nat a g =? bits_to_nat a f)%nat eqn:Ea;
        destruct (bits_to_nat gap (fun j => g (c + 1 + j)%nat) =? bits_to_nat gap (fun j => f (c + 1 + j)%nat))%nat eqn:Egap;
        destruct (bits_to_nat b (fun j => g (a + k + j)%nat) =? bits_to_nat b (fun j => f (a + k + j)%nat))%nat eqn:Eb;
        destruct (g c) eqn:Hgc, (f c) eqn:Hfc, (g t) eqn:Hgt, (f t) eqn:Hft; simpl; try lca.
        all: exfalso; apply Eall; apply Hiff;
          repeat split; try (apply Nat.eqb_eq; assumption); reflexivity.
    }
    etransitivity; [apply big_sum_C_unique with (k := bits_to_nat N g');
      [exact Hg'_lt
      |intros j Hj Hneq;
       match goal with |- ?lhs * _ = _ =>
         transitivity ((if (j =? bits_to_nat N g')%nat then Complex.C1 else C0) * v j 0%nat);
         [f_equal; exact (Hentry j Hj)|rewrite (proj2 (Nat.eqb_neq _ _) Hneq); lca]
       end]|].
    match goal with |- ?lhs * _ = _ =>
      transitivity ((if (bits_to_nat N g' =? bits_to_nat N g')%nat then Complex.C1 else C0) * v (bits_to_nat N g') 0%nat);
      [f_equal; exact (Hentry (bits_to_nat N g') Hg'_lt)|rewrite Nat.eqb_refl; unfold amp; lca]
    end.
  - (* Case t < c *)
    assert (Hlt : (t < c)%nat) by lia.
    rewrite (proj2 (Nat.ltb_ge c t) Hge), (proj2 (Nat.ltb_lt t c) Hlt).
    unfold pad.
    set (gap := (c - t - 1)%nat).
    assert (Hle : (t + (1 + gap + 1) <=? N)%nat = true) by (apply Nat.leb_le; unfold gap; lia).
    rewrite Hle.
    set (a := t). set (k := (1 + gap + 1)%nat). set (b := (N - (t + k))%nat).
    assert (Hdim : N = (a + k + b)%nat) by (unfold a, k, b, gap; lia).
    assert (Hentry : forall col, (col < 2 ^ N)%nat ->
      (@kron (2 ^ a * 2 ^ k) (2 ^ a * 2 ^ k) (2 ^ b) (2 ^ b)
        (@kron (2 ^ a) (2 ^ a) (2 ^ k) (2 ^ k) (I (2 ^ a))
          (σx ⊗ I (2 ^ gap) ⊗ ∣1⟩⟨1∣ .+ I 2 ⊗ I (2 ^ gap) ⊗ ∣0⟩⟨0∣))
        (I (2 ^ b))) (bits_to_nat N g) col =
      if (col =? bits_to_nat N g')%nat then Complex.C1 else C0).
    {
      intros col Hcol.
      set (f := bit_at N col).
      assert (Hcol_eq : col = bits_to_nat N f) by (symmetry; apply bits_to_nat_bit_at; exact Hcol).
      rewrite Hcol_eq.
      unfold kron, I, Mplus, σx.
      replace N with (a + k + b)%nat by exact (eq_sym Hdim).
      pose proof (div_mod_split3 a k b g) as [Hdg [Hmg [Hdga Hmga]]].
      pose proof (div_mod_split3 a k b f) as [Hdf [Hmf [Hdfa Hmfa]]].
      assert (Hsplit_k_g : bits_to_nat k (fun j => g (a + j)%nat) =
        ((b2n (g t) * 2 ^ gap + bits_to_nat gap (fun j => g (t + 1 + j)%nat)) * 2 + b2n (g c))%nat).
      { unfold k, a.
        rewrite bits_to_nat_split3, !bits_to_nat_pow_2_1, Nat.add_0_r, Nat.pow_1_r.
        f_equal; [f_equal; f_equal; apply bits_to_nat_ext; intros j Hj; f_equal; lia | f_equal; f_equal; unfold gap; lia]. }
      assert (Hsplit_k_f : bits_to_nat k (fun j => f (a + j)%nat) =
        ((b2n (f t) * 2 ^ gap + bits_to_nat gap (fun j => f (t + 1 + j)%nat)) * 2 + b2n (f c))%nat).
      { unfold k, a.
        rewrite bits_to_nat_split3, !bits_to_nat_pow_2_1, Nat.add_0_r, Nat.pow_1_r.
        f_equal; [f_equal; f_equal; apply bits_to_nat_ext; intros j Hj; f_equal; lia | f_equal; f_equal; unfold gap; lia]. }
      rewrite Hdga, Hmga, Hdfa, Hmfa, Hmg, Hmf, Hsplit_k_g, Hsplit_k_f.
      assert (Hdiv_inner : forall (bt : bool) (mg : nat) (bc : bool), (mg < 2 ^ gap)%nat -> let x := ((b2n bt * 2 ^ gap + mg) * 2 + b2n bc)%nat in (x / 2 = (b2n bt * 2 ^ gap + mg) /\ x mod 2 = b2n bc /\ (x / 2) / 2 ^ gap = b2n bt /\ (x / 2) mod 2 ^ gap = mg)%nat).
      {
        intros bt mg bc Hmg_lt x.
        assert (Hbc_lt : (b2n bc < 2)%nat) by (unfold b2n; destruct bc; lia).
        assert (Hgap_pos : (0 < 2 ^ gap)%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
        assert (Hd2 : (x / 2 = b2n bt * 2 ^ gap + mg)%nat).
        { unfold x; rewrite (Nat.add_comm _ (b2n bc)), Nat.div_add by lia; rewrite Nat.div_small by exact Hbc_lt; lia. }
        assert (Hm2 : (x mod 2 = b2n bc)%nat).
        { unfold x; rewrite (Nat.add_comm _ (b2n bc)), Nat.Div0.mod_add; rewrite Nat.mod_small by exact Hbc_lt; reflexivity. }
        repeat split; try assumption.
        - rewrite Hd2, (Nat.add_comm _ mg), Nat.div_add by lia; rewrite Nat.div_small by exact Hmg_lt; lia.
        - rewrite Hd2, (Nat.add_comm _ mg), Nat.Div0.mod_add; rewrite Nat.mod_small by exact Hmg_lt; reflexivity.
      }
      pose proof (Hdiv_inner (g t) (bits_to_nat gap (fun j => g (t + 1 + j)%nat)) (g c) (bits_to_nat_lt _ _))
        as [Hg2 [Hg2m [Hg3 Hg3m]]].
      pose proof (Hdiv_inner (f t) (bits_to_nat gap (fun j => f (t + 1 + j)%nat)) (f c) (bits_to_nat_lt _ _))
        as [Hf2 [Hf2m [Hf3 Hf3m]]].
      rewrite Hg3, Hg3m, Hf3, Hf3m, Hg2m, Hf2m.
      rewrite !braket1_entry, !braket0_entry by (unfold b2n; destruct (g c), (f c); lia).
      assert (Hlt_a : (bits_to_nat a g <? 2 ^ a)%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
      assert (Hlt_gap : (bits_to_nat gap (fun j => g (t + 1 + j)%nat) <? 2 ^ gap)%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
      assert (Hlt_b : (bits_to_nat b (fun j => g (a + k + j)%nat) <? 2 ^ b)%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
      rewrite Hlt_a, Hlt_gap, Hlt_b.
      assert (Hiff : bits_to_nat N f = bits_to_nat N g' <->
        bits_to_nat a g = bits_to_nat a f /\
        g c = f c /\
        bits_to_nat gap (fun j => g (t + 1 + j)%nat) = bits_to_nat gap (fun j => f (t + 1 + j)%nat) /\
        bits_to_nat b (fun j => g (a + k + j)%nat) = bits_to_nat b (fun j => f (a + k + j)%nat) /\
        f t = (if g c then negb (g t) else g t)).
      {
        split.
        - intro Heq.
          assert (Hpt : forall m, (m < N)%nat -> f m = g' m)
            by (intros m Hm; exact (bits_to_nat_inj N f g' Heq m Hm)).
          assert (Hgc : g c = f c) by (rewrite Hpt by exact Hc; unfold g'; destruct (g c) eqn:Egc; [rewrite upd_bit_neq by exact Hct|]; symmetry; exact Egc).
          repeat split.
          + apply bits_to_nat_ext; intros j Hj; symmetry; rewrite Hpt by (unfold a in *; lia); unfold g'; destruct (g c); [rewrite upd_bit_neq by (unfold a in *; lia)|]; reflexivity.
          + exact Hgc.
          + apply bits_to_nat_ext; intros j Hj; symmetry; rewrite Hpt by (unfold gap in *; lia); unfold g'; destruct (g c); [rewrite upd_bit_neq by (unfold gap in *; lia)|]; reflexivity.
          + apply bits_to_nat_ext; intros j Hj; symmetry; rewrite Hpt by (unfold a, k, b, gap in *; lia); unfold g'; destruct (g c); [rewrite upd_bit_neq by (unfold a, k, b, gap in *; lia)|]; reflexivity.
          + rewrite Hpt by exact Ht; unfold g'; destruct (g c); [rewrite upd_bit_eq|]; reflexivity.
        - intros [Ea [Ec [Egap [Eb Et]]]].
          apply bits_to_nat_ext; intros m Hm.
          destruct (Nat.lt_ge_cases m t) as [H1|H1].
          + symmetry; pose proof (bits_to_nat_inj a g f Ea m H1) as Hm'; rewrite <- Hm'; unfold g'; destruct (g c); [rewrite upd_bit_neq by lia|]; reflexivity.
          + destruct (Nat.eq_dec m t) as [->|H2].
            * rewrite Et; unfold g'; destruct (g c); [rewrite upd_bit_eq|]; reflexivity.
            * destruct (Nat.lt_ge_cases m c) as [H3|H3].
              -- assert (Hoff : (m - (t + 1) < gap)%nat) by (unfold gap; lia).
                 assert (Hm_eq : (t + 1 + (m - (t + 1)) = m)%nat) by lia.
                 pose proof (bits_to_nat_inj gap _ _ Egap _ Hoff) as Hm'; simpl in Hm'; rewrite Hm_eq in Hm'.
                 rewrite <- Hm'; unfold g'; destruct (g c); [rewrite upd_bit_neq by lia|]; reflexivity.
              -- destruct (Nat.eq_dec m c) as [->|H4].
                 ++ rewrite <- Ec; unfold g'; destruct (g c) eqn:Egc; [rewrite upd_bit_neq by exact Hct|]; symmetry; exact Egc.
                 ++ assert (Hoff : (m - (a + k) < b)%nat) by (unfold a, k, b, gap; lia).
                    assert (Hm_eq : (a + k + (m - (a + k)) = m)%nat) by (unfold a, k, gap; lia).
                    pose proof (bits_to_nat_inj b _ _ Eb _ Hoff) as Hm'; simpl in Hm'; rewrite Hm_eq in Hm'.
                    rewrite <- Hm'; unfold g'; destruct (g c); [rewrite upd_bit_neq by lia|]; reflexivity.
      }
      rewrite <- !Hdim.
      destruct (bits_to_nat N f =? bits_to_nat N g')%nat eqn:Eall.
      + apply Nat.eqb_eq in Eall; apply Hiff in Eall as [Ea [Ec [Egap [Eb Et]]]].
        rewrite (proj2 (Nat.eqb_eq _ _) Ea), (proj2 (Nat.eqb_eq _ _) Egap), (proj2 (Nat.eqb_eq _ _) Eb), <- Ec, Et.
        destruct (g c), (g t); simpl; lca.
      + apply Nat.eqb_neq in Eall.
        destruct (bits_to_nat a g =? bits_to_nat a f)%nat eqn:Ea;
        destruct (bits_to_nat gap (fun j => g (t + 1 + j)%nat) =? bits_to_nat gap (fun j => f (t + 1 + j)%nat))%nat eqn:Egap;
        destruct (bits_to_nat b (fun j => g (a + k + j)%nat) =? bits_to_nat b (fun j => f (a + k + j)%nat))%nat eqn:Eb;
        destruct (g c) eqn:Hgc, (f c) eqn:Hfc, (g t) eqn:Hgt, (f t) eqn:Hft; simpl; try lca.
        all: exfalso; apply Eall; apply Hiff;
          repeat split; try (apply Nat.eqb_eq; assumption); reflexivity.
    }
    etransitivity; [apply big_sum_C_unique with (k := bits_to_nat N g');
      [exact Hg'_lt
      |intros j Hj Hneq;
       match goal with |- ?lhs * _ = _ =>
         transitivity ((if (j =? bits_to_nat N g')%nat then Complex.C1 else C0) * v j 0%nat);
         [f_equal; exact (Hentry j Hj)|rewrite (proj2 (Nat.eqb_neq _ _) Hneq); lca]
       end]|].
    match goal with |- ?lhs * _ = _ =>
      transitivity ((if (bits_to_nat N g' =? bits_to_nat N g')%nat then Complex.C1 else C0) * v (bits_to_nat N g') 0%nat);
      [f_equal; exact (Hentry (bits_to_nat N g') Hg'_lt)|rewrite Nat.eqb_refl; unfold amp; lca]
    end.
Qed.


(** ** 4. Concrete Gate Entries and [amp] Equations *)

Definition inv_sqrt2 : Complex.C := RtoC (/ R_sqrt.sqrt 2)%R.

Lemma inv_sqrt2_neq0 : inv_sqrt2 <> C0.
Proof.
  unfold inv_sqrt2; apply RtoC_neq.
  apply Rinv_neq_0_compat; apply Rgt_not_eq; apply sqrt_lt_R0; lra.
Qed.

Lemma inv_sqrt2_sq : inv_sqrt2 * inv_sqrt2 = RtoC (/ 2)%R.
Proof.
  unfold inv_sqrt2.
  rewrite <- RtoC_mult.
  apply f_equal.
  rewrite <- Rinv_mult.
  rewrite sqrt_def by lra.
  reflexivity.
Qed.

Lemma Cexp_PI_2_eq : Cexp (PI / 2)%R = Ci.
Proof.
  unfold Cexp; rewrite cos_PI2, sin_PI2; lca.
Qed.

Lemma Cexp_PI_4_sq : Cexp (PI / 4)%R * Cexp (PI / 4)%R = Ci.
Proof.
  rewrite <- Cexp_add.
  replace (PI / 4 + PI / 4)%R with (PI / 2)%R by lra.
  apply Cexp_PI_2_eq.
Qed.

Lemma Cexp_PI_4_neq0 : Cexp (PI / 4)%R <> C0.
Proof.
  intro H; apply (f_equal (fun z => z * Cexp (-(PI / 4))%R)) in H.
  rewrite <- Cexp_add in H.
  replace (PI / 4 + - (PI / 4))%R with 0%R in H by lra.
  rewrite Cexp_0, Cmult_0_l in H.
  inversion H; lra.
Qed.

Lemma rotation_H_entry : forall x y,
  (x < 2)%nat -> (y < 2)%nat ->
  rotation (PI / 2)%R 0%R PI x y =
    match x, y with
    | 1%nat, 1%nat => - inv_sqrt2
    | _, _ => inv_sqrt2
    end.
Proof.
  intros x y Hx Hy.
  unfold rotation, inv_sqrt2.
  replace (PI / 2 / 2)%R with (PI / 4)%R by lra.
  rewrite cos_PI4, sin_PI4, Rplus_0_l, Cexp_0, Cexp_PI.
  destruct x as [|[|x]], y as [|[|y]]; try lia;
  unfold Rdiv; rewrite Rmult_1_l; lca.
Qed.

Lemma rotation_P_entry : forall x y,
  (x < 2)%nat -> (y < 2)%nat ->
  rotation 0%R 0%R (PI / 2)%R x y =
    match x, y with
    | 0%nat, 0%nat => Complex.C1
    | 1%nat, 1%nat => Ci
    | _, _ => C0
    end.
Proof.
  intros x y Hx Hy; unfold rotation.
  replace (0 / 2)%R with 0%R by lra.
  rewrite cos_0, sin_0, Rplus_0_l, Cexp_PI_2_eq.
  destruct x as [|[|x]], y as [|[|y]]; try lia; lca.
Qed.

Lemma rotation_T_entry : forall x y,
  (x < 2)%nat -> (y < 2)%nat ->
  rotation 0%R 0%R (PI / 4)%R x y =
    match x, y with
    | 0%nat, 0%nat => Complex.C1
    | 1%nat, 1%nat => Cexp (PI / 4)%R
    | _, _ => C0
    end.
Proof.
  intros x y Hx Hy; unfold rotation.
  replace (0 / 2)%R with 0%R by lra.
  rewrite cos_0, sin_0, Rplus_0_l.
  destruct x as [|[|x]], y as [|[|y]]; try lia; lca.
Qed.

Local Transparent SQIR.H SQIR.P SQIR.T SQIR.CNOT Rz ueval_r ueval_cnot.

Lemma amp_UH : forall N i (v : state_vector N) g,
  (i < N)%nat ->
  amp N (uc_eval (@SQIR.H N i) × v) g =
    inv_sqrt2 * (amp N v (upd_bit g i false) +
                 (if g i then -Complex.C1 else Complex.C1) * amp N v (upd_bit g i true)).
Proof.
  intros N i v g Hi.
  unfold SQIR.H, U_H; simpl uc_eval; unfold ueval_r.
  rewrite pad_u_mul_amp by exact Hi.
  rewrite !rotation_H_entry by (unfold b2n; destruct (g i); lia).
  destruct (g i); simpl; lca.
Qed.

Lemma amp_US : forall N i (v : state_vector N) g,
  (i < N)%nat ->
  amp N (uc_eval (@SQIR.P N i) × v) g =
    (if g i then Ci else Complex.C1) * amp N v g.
Proof.
  intros N i v g Hi.
  unfold SQIR.P, Rz; simpl uc_eval; unfold ueval_r.
  rewrite pad_u_mul_amp by exact Hi.
  rewrite !rotation_P_entry by (unfold b2n; destruct (g i); lia).
  destruct (g i) eqn:Hgi; simpl; rewrite <- ?Hgi, ?amp_upd_self; lca.
Qed.

Lemma amp_UT : forall N i (v : state_vector N) g,
  (i < N)%nat ->
  amp N (uc_eval (@SQIR.T N i) × v) g =
    (if g i then Cexp (PI / 4)%R else Complex.C1) * amp N v g.
Proof.
  intros N i v g Hi.
  unfold SQIR.T, Rz; simpl uc_eval; unfold ueval_r.
  rewrite pad_u_mul_amp by exact Hi.
  rewrite !rotation_T_entry by (unfold b2n; destruct (g i); lia).
  destruct (g i) eqn:Hgi; simpl; rewrite <- ?Hgi, ?amp_upd_self; lca.
Qed.

Lemma amp_UCNOT : forall N c t (v : state_vector N) g,
  (c < N)%nat -> (t < N)%nat -> c <> t ->
  amp N (uc_eval (@SQIR.CNOT N c t) × v) g =
    amp N v (if g c then upd_bit g t (negb (g t)) else g).
Proof.
  intros N c t v g Hc Ht Hct.
  unfold SQIR.CNOT; simpl uc_eval; unfold ueval_cnot.
  apply pad_ctrl_cnot_mul_amp; assumption.
Qed.

Lemma amp_cz_on_wires : forall N iA iB (v : state_vector N) g,
  (iA < N)%nat -> (iB < N)%nat -> iA <> iB ->
  amp N (cz_on_wires N iA iB × v) g =
    (if (g iA && g iB)%bool then -Complex.C1 else Complex.C1) * amp N v g.
Proof.
  intros N iA iB v g HA HB HAB.
  unfold cz_on_wires.
  change (uc_eval (SQIR.useq (SQIR.useq (SQIR.H iB) (SQIR.CNOT iA iB)) (SQIR.H iB)))
    with (uc_eval (@SQIR.H N iB) × (uc_eval (@SQIR.CNOT N iA iB) × uc_eval (@SQIR.H N iB))).
  rewrite !Mmult_assoc.
  rewrite amp_UH by exact HB.
  rewrite !amp_UCNOT by assumption.
  rewrite !amp_UH by exact HB.
  destruct (g iA) eqn:Ha, (g iB) eqn:Hb;
  repeat first
    [ rewrite upd_bit_neq by exact HAB
    | rewrite upd_bit_eq
    | rewrite amp_upd_twice
    | rewrite Ha
    | rewrite Hb
    | progress (cbn [negb])
    | progress (cbn iota) ].
  - assert (Hself : amp N v (upd_bit g iB true) = amp N v g) by (rewrite <- Hb; apply amp_upd_self).
    rewrite Hself.
    transitivity (-(inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * amp N v g);
      [lca | rewrite inv_sqrt2_sq; lca].
  - assert (Hself : amp N v (upd_bit g iB false) = amp N v g) by (rewrite <- Hb; apply amp_upd_self).
    rewrite Hself.
    transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * amp N v g);
      [lca | rewrite inv_sqrt2_sq; lca].
  - assert (Hself : amp N v (upd_bit g iB true) = amp N v g) by (rewrite <- Hb; apply amp_upd_self).
    rewrite Hself.
    transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * amp N v g);
      [lca | rewrite inv_sqrt2_sq; lca].
  - assert (Hself : amp N v (upd_bit g iB false) = amp N v g) by (rewrite <- Hb; apply amp_upd_self).
    rewrite Hself.
    transitivity ((inv_sqrt2 * inv_sqrt2) * (Complex.C1 + Complex.C1) * amp N v g);
      [lca | rewrite inv_sqrt2_sq; lca].
Qed.


(** ** 5. Measurement, Projector, Allocation, Unitary, and Transfer Lemmas *)

Lemma amp_proj : forall N i b (v : state_vector N) g,
  (i < N)%nat ->
  amp N (proj i N b × v) g =
    if Bool.eqb (g i) b then amp N v g else C0.
Proof.
  intros N i b v g Hi.
  unfold proj.
  rewrite pad_u_mul_amp by exact Hi.
  unfold bool_to_matrix.
  destruct b;
  rewrite ?braket1_entry, ?braket0_entry by (unfold b2n; destruct (g i); lia);
  destruct (g i) eqn:Hgi; simpl;
  rewrite <- ?Hgi, ?amp_upd_self; lca.
Qed.

Lemma proj_norm_nonzero_iff : forall N i b (v : state_vector N),
  (i < N)%nat ->
  @WF_Matrix (2 ^ N) 1 v ->
  (norm (proj i N b × v) <> 0%R <-> exists f, f i = b /\ amp N v f <> C0).
Proof.
  intros N i b v Hi Hv.
  assert (Hwf : @WF_Matrix (2 ^ N) 1 (proj i N b × v))
    by (apply WF_mult; [apply WF_proj|exact Hv]).
  rewrite (norm_nonzero_iff_nonzero _ Hwf).
  split.
  - intro Hnz.
    apply NNPP; intro Hno.
    apply Hnz.
    apply (@mat_equiv_eq (2 ^ N) 1); [exact Hwf|apply WF_Zero|].
    intros r c Hr Hc; assert (c = 0%nat) by lia; subst c.
    rewrite <- (bits_to_nat_bit_at N r Hr).
    change (amp N (proj i N b × v) (bit_at N r) = C0).
    rewrite amp_proj by exact Hi.
    destruct (Bool.eqb (bit_at N r i) b) eqn:Eb; [|reflexivity].
    apply Bool.eqb_prop in Eb.
    apply NNPP; intro Hne.
    apply Hno; exists (bit_at N r); split; assumption.
  - intros [f [Hfi Hne]] Hzero.
    assert (Hamp := f_equal (fun m => m (bits_to_nat N f) 0%nat) Hzero).
    change (amp N (proj i N b × v) f = C0) in Hamp.
    rewrite amp_proj, Hfi, Bool.eqb_reflx in Hamp by exact Hi.
    contradiction.
Qed.

Lemma amp_remove_measured_wire : forall n i b (v : state_vector (S n)) g,
  (i <= n)%nat ->
  amp n (@Mmult (2 ^ n) (2 ^ (S n)) 1 (remove_measured_wire_operator n i b) v) g =
    amp (S n) v (ins_bit i b g).
Proof.
  intros n i b v g Hi.
  unfold amp, Mmult.
  set (k := bits_to_nat (S n) (ins_bit i b g)).
  assert (Hk_lt : (k < 2 ^ (S n))%nat) by apply bits_to_nat_lt.
  assert (Hentry : forall col, (col < 2 ^ (S n))%nat ->
    remove_measured_wire_operator n i b (bits_to_nat n g) col =
      if (col =? k)%nat then Complex.C1 else C0).
  {
    intros col Hcol.
    unfold remove_measured_wire_operator.
    set (f := bit_at (S n) col).
    assert (Hcol_eq : col = bits_to_nat (S n) f) by (symmetry; apply bits_to_nat_bit_at; exact Hcol).
    rewrite Hcol_eq.
    unfold kron, I.
    assert (Hdim_n : n = (i + (n - i))%nat) by lia.
    assert (Hdim_Sn : S n = (i + 1 + (n - i))%nat) by lia.
    assert (Hsplit_g : (bits_to_nat n g = bits_to_nat (n - i) (fun j => g (i + j)%nat) + bits_to_nat i g * 2 ^ (n - i))%nat).
    { transitivity (bits_to_nat (i + (n - i))%nat g); [f_equal; exact Hdim_n | rewrite bits_to_nat_split; lia]. }
    assert (Hpos : (0 < 2 ^ (n - i))%nat) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
    assert (Hlt_suf : (bits_to_nat (n - i) (fun j => g (i + j)%nat) < 2 ^ (n - i))%nat) by apply bits_to_nat_lt.
    assert (Hdiv_g : (bits_to_nat n g / 2 ^ (n - i) = bits_to_nat i g)%nat).
    { rewrite Hsplit_g, Nat.div_add by lia; rewrite Nat.div_small by exact Hlt_suf; lia. }
    assert (Hmod_g : (bits_to_nat n g mod 2 ^ (n - i) = bits_to_nat (n - i) (fun j => g (i + j)%nat))%nat).
    { rewrite Hsplit_g, Nat.Div0.mod_add; rewrite Nat.mod_small by exact Hlt_suf; reflexivity. }
    replace (S n) with (i + 1 + (n - i))%nat by exact (eq_sym Hdim_Sn).
    pose proof (div_mod_split3 i 1 (n - i) f) as [Hdf [Hmf [Hdfa Hmfa]]].
    rewrite Nat.pow_1_r in Hdf, Hdfa, Hmfa.
    rewrite Hdiv_g, Hmod_g, Hdfa, Hmfa, Hmf, bits_to_nat_pow_2_1, Nat.add_0_r.
    assert (Hlt_i : (bits_to_nat i g <? 2 ^ i)%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
    assert (Hlt_b : (bits_to_nat (n - i) (fun j => g (i + j)%nat) <? 2 ^ (n - i))%nat = true) by (apply Nat.ltb_lt; apply bits_to_nat_lt).
    rewrite Nat.div_1_r, Nat.mod_1_r, Hlt_i, Hlt_b.
    rewrite bra_bit_entry by (unfold b2n; destruct (f i); lia).
    assert (Hiff : bits_to_nat (i + 1 + (n - i)) f = k <->
      bits_to_nat i g = bits_to_nat i f /\
      f i = b /\
      bits_to_nat (n - i) (fun j => g (i + j)%nat) = bits_to_nat (n - i) (fun j => f (i + 1 + j)%nat)).
    {
      unfold k; replace (S n) with (i + 1 + (n - i))%nat by exact (eq_sym Hdim_Sn).
      split.
      - intro Heq.
        assert (Hpt : forall m, (m < i + 1 + (n - i))%nat -> f m = ins_bit i b g m) by (intros m Hm; exact (bits_to_nat_inj _ _ _ Heq m Hm)).
        repeat split.
        + apply bits_to_nat_ext; intros j Hj; symmetry; rewrite Hpt by lia; apply ins_bit_lt; exact Hj.
        + rewrite Hpt by lia; apply ins_bit_eq.
        + apply bits_to_nat_ext; intros j Hj; symmetry; rewrite Hpt by lia; rewrite ins_bit_gt by lia; f_equal; lia.
      - intros [Ei [Eb Es]].
        apply bits_to_nat_ext; intros m Hm.
        destruct (Nat.lt_ge_cases m i) as [Hlt|Hge].
        + rewrite ins_bit_lt by exact Hlt; symmetry; exact (bits_to_nat_inj _ _ _ Ei m Hlt).
        + destruct (Nat.eq_dec m i) as [->|Hgt].
          * rewrite ins_bit_eq; exact Eb.
          * rewrite ins_bit_gt by lia.
            assert (Hm_eq : (i + 1 + (m - (i + 1)) = m)%nat) by lia.
            assert (Hm_eq2 : (i + (m - (i + 1)) = m - 1)%nat) by lia.
            pose proof (bits_to_nat_inj _ _ _ Es (m - (i + 1)) ltac:(lia)) as Hs; simpl in Hs.
            rewrite Hm_eq, Hm_eq2 in Hs; symmetry; exact Hs.
    }
    destruct (bits_to_nat (i + 1 + (n - i)) f =? k)%nat eqn:Eall.
    - apply Nat.eqb_eq in Eall; apply Hiff in Eall as [Ei [Eb Es]].
      rewrite (proj2 (Nat.eqb_eq _ _) Ei), (proj2 (Nat.eqb_eq _ _) Es), Eb.
      destruct b; simpl; lca.
    - apply Nat.eqb_neq in Eall.
      destruct (bits_to_nat i g =? bits_to_nat i f)%nat eqn:Ei;
      destruct (bits_to_nat (n - i) (fun j => g (i + j)%nat) =? bits_to_nat (n - i) (fun j => f (i + 1 + j)%nat))%nat eqn:Es;
      destruct b, (f i) eqn:Hfi; simpl; try lca.
      all: exfalso; apply Eall; apply Hiff;
        repeat split; try (apply Nat.eqb_eq; assumption); reflexivity.
  }
  etransitivity; [apply big_sum_C_unique with (k := k); [exact Hk_lt|intros j Hj Hneq; rewrite (Hentry j Hj), (proj2 (Nat.eqb_neq _ _) Hneq); lca]|].
  rewrite (Hentry k Hk_lt), Nat.eqb_refl; lca.
Qed.

Lemma quantum_map_lookup_unique : forall qm (Hqm : quantum_map_wf qm) q1 q2 p1 p2 n,
  qm q1 = Some (p1, n) -> qm q2 = Some (p2, n) -> q1 = q2.
Proof.
  intros qm [Hnd _] q1 q2 p1 p2 n H1 H2.
  pose proof (proj2 (proj2 (specs _ _ qm) q1 (p1, n)) H1) as Hin1.
  pose proof (proj2 (proj2 (specs _ _ qm) q2 (p2, n)) H2) as Hin2.
  assert (Hkey_nd : NoDup (map fst (elems _ _ qm))) by exact (proj1 (specs _ _ qm)).
  revert Hnd Hkey_nd Hin1 Hin2.
  generalize (elems qubit_reference (participant * nat) qm) as l.
  induction l as [|[k [pk nk]] tl IH]; simpl; intros Hnd Hknd Hin1 Hin2; [contradiction|].
  inversion Hnd as [|? ? Hnni Hnd']; subst.
  inversion Hknd as [|? ? Hnki Hknd']; subst.
  destruct Hin1 as [E1|Hin1]; destruct Hin2 as [E2|Hin2].
  - congruence.
  - inversion E1; subst; exfalso; apply Hnni.
    apply in_map_iff; exists (q2, (p2, n)); auto.
  - inversion E2; subst; exfalso; apply Hnni.
    apply in_map_iff; exists (q1, (p1, n)); auto.
  - exact (IH Hnd' Hknd' Hin1 Hin2).
Qed.

Lemma quantum_map_lookup_owner_eq : forall (qm : finite_map qubit_reference (participant * nat)) q p1 p2 n1 n2,
  qm q = Some (p1, n1) -> qm q = Some (p2, n2) -> p1 = p2 /\ n1 = n2.
Proof. intros; split; congruence. Qed.

Lemma add_new_qubit_map_eq : forall qs p q Hfresh,
  qstate_map (add_new_qubit qs p q Hfresh) q = Some (p, qstate_dim qs).
Proof.
  intros; unfold qstate_map, add_new_qubit, qstate_dim; simpl.
  apply insert_eq.
Qed.

Lemma add_new_qubit_map_neq : forall qs p q Hfresh r,
  r <> q ->
  qstate_map (add_new_qubit qs p q Hfresh) r = qstate_map qs r.
Proof.
  intros; unfold qstate_map, add_new_qubit; simpl.
  apply insert_neq; congruence.
Qed.

Lemma add_new_qubit_dim : forall qs p q Hfresh,
  qstate_dim (add_new_qubit qs p q Hfresh) = S (qstate_dim qs).
Proof.
  intros qs p q Hfresh; unfold qstate_dim, add_new_qubit, qstate_map; simpl.
  rewrite replace_or_add_fresh_append by exact Hfresh.
  rewrite length_app; simpl; lia.
Qed.

Lemma add_new_qubit_amp : forall qs p q Hfresh f,
  amp (S (qstate_dim qs))
    (transport_state_vector (add_new_qubit_dim qs p q Hfresh)
      (qstate_vec (add_new_qubit qs p q Hfresh))) f =
    if f (qstate_dim qs) then C0 else amp (qstate_dim qs) (qstate_vec qs) f.
Proof.
  intros qs p q Hfresh f.
  rewrite amp_transport_state_vector; unfold amp.
  exact (eq_trans
    (f_equal (fun k => (qstate_vec qs ⊗ ∣0⟩) (bits_to_nat k f) 0%nat)
      (add_new_qubit_dim qs p q Hfresh))
    (amp_kron_ket0 (qstate_dim qs) (qstate_vec qs) f)).
Qed.

Lemma transfer_qubit_map_eq : forall qm Hqm sv Hsv new q old n Hlookup,
  qstate_map (transfer_qubit_from_lookup qm Hqm sv Hsv new q old n Hlookup) q = Some (new, n).
Proof.
  intros; unfold qstate_map, transfer_qubit_from_lookup; simpl; apply insert_eq.
Qed.

Lemma transfer_qubit_map_neq : forall qm Hqm sv Hsv new q old n Hlookup r,
  r <> q ->
  qstate_map (transfer_qubit_from_lookup qm Hqm sv Hsv new q old n Hlookup) r = qm r.
Proof.
  intros; unfold qstate_map, transfer_qubit_from_lookup; simpl; apply insert_neq; congruence.
Qed.

Lemma transfer_qubit_dim : forall qm Hqm sv Hsv new q old n Hlookup,
  qstate_dim (transfer_qubit_from_lookup qm Hqm sv Hsv new q old n Hlookup) =
    Datatypes.length (elems _ _ qm).
Proof.
  intros; unfold qstate_dim, qstate_map, transfer_qubit_from_lookup; simpl.
  apply replace_or_add_In_length.
  exists (old, n); apply (proj2 (proj2 (specs _ _ qm) q (old, n))); exact Hlookup.
Qed.

Lemma transfer_qubit_amp : forall qm Hqm sv Hsv new q old n Hlookup f,
  amp (Datatypes.length (elems _ _ qm))
    (transport_state_vector (transfer_qubit_dim qm Hqm sv Hsv new q old n Hlookup)
      (qstate_vec (transfer_qubit_from_lookup qm Hqm sv Hsv new q old n Hlookup))) f =
    amp (Datatypes.length (elems _ _ qm)) sv f.
Proof.
  intros; rewrite amp_transport_state_vector; unfold amp.
  exact (f_equal (fun k => sv (bits_to_nat k f) 0%nat)
    (transfer_qubit_dim qm Hqm sv Hsv new q old n Hlookup)).
Qed.

Lemma remove_and_reindex_lookup_eq : forall qm q idx,
  remove_and_reindex_qubit_map qm q idx q = None.
Proof.
  intros; unfold remove_and_reindex_qubit_map, reindex_quantum_map; cbn [m].
  rewrite delete_eq; reflexivity.
Qed.

Lemma remove_and_reindex_lookup_neq : forall qm q idx r,
  r <> q ->
  remove_and_reindex_qubit_map qm q idx r =
    option_map (shift_qubit_index idx) (qm r).
Proof.
  intros qm q idx r Hneq; unfold remove_and_reindex_qubit_map, reindex_quantum_map; cbn [m].
  rewrite delete_neq by congruence; reflexivity.
Qed.

Lemma shift_wire_index_lt : forall idx w, (w < idx)%nat -> shift_wire_index idx w = w.
Proof. intros idx w H; unfold shift_wire_index; rewrite (proj2 (Nat.ltb_ge idx w) ltac:(lia)); reflexivity. Qed.

Lemma shift_wire_index_gt : forall idx w, (idx < w)%nat -> shift_wire_index idx w = Nat.pred w.
Proof. intros idx w H; unfold shift_wire_index; rewrite (proj2 (Nat.ltb_lt idx w) H); reflexivity. Qed.

Lemma apply_unitary_1_inv : forall qs (U : quantum_gate 1) q qs' idx owner Hlen Hdim,
  apply_unitary (qstate_map qs) (proj2_sig (projT1 qs))
    (qstate_vec qs) (proj2_sig (projT2 qs)) U (q :: nil) Hlen Hdim = Some qs' ->
  qstate_map qs q = Some (owner, idx) ->
  exists (Hdim_eq : qstate_dim qs' = qstate_dim qs),
    qstate_map qs' = qstate_map qs /\
    forall g,
      amp (qstate_dim qs) (transport_state_vector Hdim_eq (qstate_vec qs')) g =
        amp (qstate_dim qs)
          (uc_eval (match U with
                    | UH => @SQIR.H (qstate_dim qs) idx
                    | US => @SQIR.P (qstate_dim qs) idx
                    | UT => @SQIR.T (qstate_dim qs) idx
                    | UCNOT => @SQIR.H (qstate_dim qs) idx
                    end) × qstate_vec qs) g.
Proof.
  intros qs U q qs' idx owner Hlen Hdim Happ Hlookup.
  unfold apply_unitary in Happ.
  destruct (lt_dec 0 (Datatypes.length (elems _ _ (qstate_map qs)))) as [Hpos|]; try discriminate.
  destruct (le_dec 1 (Datatypes.length (elems _ _ (qstate_map qs)))) as [Hle|]; try discriminate.
  match goal with H : (match ?x with _ => _ end = _) |- _ => destruct x as [Hnd|]; [|discriminate] end.
  destruct (get_all_values_certified (qstate_map qs) (q :: nil)) as [[lpn Hlpn]|] eqn:Hget; try discriminate.
  inversion Happ; subst qs'.
  exists eq_refl; split; [reflexivity|].
  assert (Hidx_eq : map snd lpn = idx :: nil).
  { pose proof Hlpn as Hlpn0; simpl in Hlpn0; rewrite Hlookup in Hlpn0; simpl in Hlpn0; inversion Hlpn0; reflexivity. }
  intro g.
  unfold qstate_vec; simpl.
  assert (Hbase : forall idxs Hidxs, idxs = idx :: nil ->
    uc_eval (proj1_sig (base_to_ucom U idxs Hidxs)) =
    uc_eval (match U with
             | UH => @SQIR.H (qstate_dim qs) idx
             | US => @SQIR.P (qstate_dim qs) idx
             | UT => @SQIR.T (qstate_dim qs) idx
             | UCNOT => @SQIR.H (qstate_dim qs) idx
             end)).
  { intros idxs Hidxs ->; dependent destruction U; simpl; reflexivity. }
  rewrite (Hbase (map snd lpn) _ Hidx_eq); reflexivity.
Qed.

Lemma apply_unitary_2_inv : forall qs (U : quantum_gate 2) q1 q2 qs' i1 i2 p1 p2 Hlen Hdim,
  apply_unitary (qstate_map qs) (proj2_sig (projT1 qs))
    (qstate_vec qs) (proj2_sig (projT2 qs)) U (q1 :: q2 :: nil) Hlen Hdim = Some qs' ->
  qstate_map qs q1 = Some (p1, i1) ->
  qstate_map qs q2 = Some (p2, i2) ->
  exists (Hdim_eq : qstate_dim qs' = qstate_dim qs),
    qstate_map qs' = qstate_map qs /\
    forall g,
      amp (qstate_dim qs) (transport_state_vector Hdim_eq (qstate_vec qs')) g =
        amp (qstate_dim qs) (uc_eval (@SQIR.CNOT (qstate_dim qs) i1 i2) × qstate_vec qs) g.
Proof.
  intros qs U q1 q2 qs' i1 i2 p1 p2 Hlen Hdim Happ H1 H2.
  unfold apply_unitary in Happ.
  destruct (lt_dec 0 (Datatypes.length (elems _ _ (qstate_map qs)))) as [Hpos|]; try discriminate.
  destruct (le_dec 2 (Datatypes.length (elems _ _ (qstate_map qs)))) as [Hle|]; try discriminate.
  match goal with H : (match ?x with _ => _ end = _) |- _ => destruct x as [Hnd|]; [|discriminate] end.
  destruct (get_all_values_certified (qstate_map qs) (q1 :: q2 :: nil)) as [[lpn Hlpn]|] eqn:Hget; try discriminate.
  inversion Happ; subst qs'.
  exists eq_refl; split; [reflexivity|].
  assert (Hidx_eq : map snd lpn = i1 :: i2 :: nil).
  { pose proof Hlpn as Hlpn0; simpl in Hlpn0; rewrite H1, H2 in Hlpn0; simpl in Hlpn0; inversion Hlpn0; reflexivity. }
  intro g.
  unfold qstate_vec; simpl.
  assert (Hbase : forall idxs Hidxs, idxs = i1 :: i2 :: nil ->
    uc_eval (proj1_sig (base_to_ucom U idxs Hidxs)) =
    uc_eval (@SQIR.CNOT (qstate_dim qs) i1 i2)).
  { intros idxs Hidxs ->; dependent destruction U; simpl; reflexivity. }
  rewrite (Hbase (map snd lpn) _ Hidx_eq); reflexivity.
Qed.

Lemma measure_qubit_nonzero_amp : forall qs qs' Hprob q p idx r Hlookup Hlen Hnonzero,
  (Hprob, qs') = measure_qubit_from_nonzero
    (qstate_map qs) (proj2_sig (projT1 qs))
    (qstate_vec qs) (proj2_sig (projT2 qs))
    q p idx r Hlookup Hlen Hnonzero ->
  exists (rem : nat) (Hdim : qstate_dim qs = S rem) (Hdim' : qstate_dim qs' = rem) (c : Complex.C),
    c <> C0 /\
    qstate_map qs' = remove_and_reindex_qubit_map (qstate_map qs) q idx /\
    (idx <= rem)%nat /\
    (forall g,
      amp rem (transport_state_vector Hdim' (qstate_vec qs')) g =
        c * amp (S rem) (transport_state_vector Hdim (qstate_vec qs)) (ins_bit idx r g)).
Proof.
  intros qs qs' Hprob q p idx r Hlookup Hlen Hnonzero Hmeas.
  set (rem := Nat.pred (qstate_dim qs)).
  set (Hdim := eq_sym (Nat.succ_pred_pos (qstate_dim qs) Hlen) : qstate_dim qs = S rem).
  pose proof (measure_qubit_nonzero_map
    (qstate_map qs) (proj2_sig (projT1 qs))
    (qstate_vec qs) (proj2_sig (projT2 qs))
    q p idx r Hlookup Hlen Hnonzero) as Hmap'.
  unfold measure_qubit_from_nonzero in Hmeas.
  rewrite <- Hmeas in Hmap'; simpl in Hmap'.
  change (qstate_map qs' = remove_and_reindex_qubit_map (qstate_map qs) q idx) in Hmap'.
  assert (Hdim' : qstate_dim qs' = rem).
  {
    unfold qstate_dim. rewrite Hmap'.
    pose proof (remove_and_reindex_qubit_map_length (qstate_map qs) q p idx Hlookup) as Hl.
    change (Datatypes.length (elems _ _ (qstate_map qs))) with (qstate_dim qs) in Hl.
    rewrite Hdim in Hl; exact Hl.
  }
  assert (Hidx_lt : (idx < S rem)%nat).
  { rewrite <- Hdim; eapply quantum_map_lookup_index_lt; [exact (proj2_sig (projT1 qs))|exact Hlookup]. }
  assert (Hidx_le : (idx <= rem)%nat) by lia.
  unfold measure_qubit_from_nonzero, measure_qubit_nonzero in Hmeas.
  pose proof (f_equal snd Hmeas) as Hqs'; simpl in Hqs'.
  set (sv_S := transport_state_vector Hdim (qstate_vec qs)).
  set (proj_v := @Mmult (2 ^ (S rem)) (2 ^ (S rem)) 1 (proj idx (S rem) r) sv_S).
  set (rem_v := @Mmult (2 ^ rem) (2 ^ (S rem)) 1 (remove_measured_wire_operator rem idx r) proj_v).
  assert (Hvec_eq : transport_state_vector Hdim' (qstate_vec qs') = normalize_removed_wire rem_v).
  { change (@eq (nat -> nat -> Complex.C) (transport_state_vector Hdim' (qstate_vec qs')) (normalize_removed_wire rem_v)).
    transitivity (proj1_sig (projT2 qs')).
    - exact (transport_state_vector_value _ _ Hdim' (qstate_vec qs')).
    - rewrite Hqs'; unfold measure_qubit_nonzero_at_dimension;
      cbn -[transport_state_vector normalize_removed_wire remove_measured_wire
        proj Mmult remove_and_reindex_qubit_map];
      match goal with
      | |- transport_state_vector ?H ?v = _ => exact (transport_state_vector_value _ _ H v)
      end. }
  assert (Hproj_wf : @WF_Matrix (2 ^ (S rem)) 1 proj_v)
    by (apply WF_mult; [apply WF_proj|apply WF_transport_state_vector; exact (proj1 (proj2_sig (projT2 qs)))]).
  assert (Hrem_wf : @WF_Matrix (2 ^ rem) 1 rem_v)
    by (apply WF_mult; [apply remove_measured_wire_operator_wf; exact Hidx_le|exact Hproj_wf]).
  assert (Hnz_sv : norm proj_v <> 0%R).
  {
    unfold proj_v, sv_S.
    intro Hz. apply Hnonzero.
    change (norm (proj idx (qstate_dim qs) r × qstate_vec qs) = 0%R).
    rewrite <- (@transport_state_vector_norm (qstate_dim qs) (S rem) Hdim (proj idx (qstate_dim qs) r × qstate_vec qs)).
    rewrite (@transport_state_vector_proj (qstate_dim qs) (S rem) Hdim idx r (qstate_vec qs)).
    exact Hz.
  }
  assert (Hproj_nz : proj_v <> Zero)
    by (intro Hz; apply Hnz_sv; apply (proj2 (norm_zero_iff_zero _ Hproj_wf)); exact Hz).
  assert (Hrem_nz : rem_v <> Zero).
  {
    change (remove_measured_wire (result:=r) Hidx_le proj_v <> Zero).
    eapply remove_measured_wire_nonzero; [|exact Hproj_nz].
    unfold proj_v; rewrite <- Mmult_assoc, proj_twice_eq; reflexivity.
  }
  assert (Hrem_amp : forall g, amp rem rem_v g = amp (S rem) (transport_state_vector Hdim (qstate_vec qs)) (ins_bit idx r g)).
  { intro g; unfold rem_v, proj_v, sv_S.
    rewrite amp_remove_measured_wire by exact Hidx_le.
    rewrite amp_proj by exact Hidx_lt.
    rewrite ins_bit_eq, Bool.eqb_reflx; reflexivity. }
  clearbody proj_v rem_v; clear sv_S; clearbody Hdim rem.
  destruct rem as [|rem'].
  - (* rem = 0: rem_v is 1x1 nonzero, normalize_removed_wire rem_v = I 1 *)
    assert (Hval_nz : rem_v 0%nat 0%nat <> C0).
    {
      intro Hz; apply Hrem_nz.
      apply (@mat_equiv_eq (2 ^ 0) 1); [exact Hrem_wf|apply WF_Zero|].
      intros row col Hr Hc; simpl in Hr.
      assert (row = 0%nat) by lia; assert (col = 0%nat) by lia; subst; exact Hz.
    }
    exists 0%nat, Hdim, Hdim', (/ rem_v 0%nat 0%nat).
    refine (conj _ (conj _ (conj _ _))).
    + intro Hz; apply Hval_nz; exact (proj1 (Cinv_eq_0_iff _) Hz).
    + exact Hmap'.
    + lia.
    + intro g; unfold amp at 1; rewrite Hvec_eq.
      change (I 1 (bits_to_nat 0 g) 0%nat =
        / rem_v 0%nat 0%nat * amp 1 (transport_state_vector Hdim (qstate_vec qs)) (ins_bit idx r g)).
      assert (H0 : amp 1 (transport_state_vector Hdim (qstate_vec qs)) (ins_bit idx r g) = rem_v 0%nat 0%nat)
        by (symmetry; exact (Hrem_amp g)).
      rewrite H0, Cinv_l by exact Hval_nz.
      simpl; unfold I; simpl; reflexivity.
  - (* rem = S rem': normalize_removed_wire rem_v = (1 / norm rem_v)%R .* rem_v *)
    assert (Hc_pos : (0 < norm rem_v)%R)
      by (exact (positive_norm_of_nonzero (S rem') rem_v Hrem_wf Hrem_nz)).
    exists (S rem'), Hdim, Hdim', (RtoC (1 / norm rem_v)%R).
    refine (conj _ (conj _ (conj _ _))).
    + apply RtoC_neq; unfold Rdiv; apply Rmult_integral_contrapositive_currified;
        [lra|apply Rinv_neq_0_compat; lra].
    + exact Hmap'.
    + lia.
    + intro g; unfold amp at 1; rewrite Hvec_eq.
      change (((RtoC (1 / norm rem_v)%R) .* rem_v) (bits_to_nat (S rem') g) 0%nat =
        RtoC (1 / norm rem_v)%R * amp (S (S rem')) (transport_state_vector Hdim (qstate_vec qs)) (ins_bit idx r g)).
      unfold scale; f_equal.
      exact (Hrem_amp g).
Qed.

(** ** 6. Recursion-Free [step] / [multistep] Helpers *)

Fixpoint rec_free (P : process) : Prop :=
  match P with
  | p_end _ => True
  | p_rec _ => False
  | p_send _ _ _ P' => rec_free P'
  | p_recv _ xs =>
      (fix rec_free_slist (l : slist process) : Prop :=
         match l with
         | slist_x P' => rec_free P'
         | slist_xs None tl => rec_free_slist tl
         | slist_xs (Some P') tl => rec_free P' /\ rec_free_slist tl
         end) xs
  | p_newq P' => rec_free P'
  | p_unitary _ _ _ P' => rec_free P'
  | p_measure _ P' => rec_free P'
  | p_ite _ P1 P0 => rec_free P1 /\ rec_free P0
  | p_var _ _ => True
  end.

Lemma rec_free_nonrec : forall P, rec_free P -> forall R, P <> p_rec R.
Proof. intros P H R ->; exact H. Qed.

Lemma unfoldM_lookup_eq_of_nonrec : forall M M' p P,
  unfoldM M M' -> M p = Some P -> (forall R, P <> p_rec R) -> M' p = Some P.
Proof. exact unfoldM_lookup_nonrec. Qed.

Lemma unfoldM_finished_contra : forall M M' p P,
  unfoldM M M' -> M p = Some P ->
  (forall R, P <> p_rec R) -> (forall lz, P <> p_end lz) ->
  ~ finished M'.
Proof.
  intros M M' p P Hunf Hp Hnr Hne Hfin.
  pose proof (unfoldM_lookup_nonrec M M' p P Hunf Hp Hnr) as Hp'.
  destruct (Hfin p P Hp') as [lz Hpre].
  pose proof (precongP_nonrec P (p_end lz) Hpre Hnr) as Heq.
  exact (Hne lz (eq_sym Heq)).
Qed.

Lemma unfoldM_dom_some : forall M M' p,
  unfoldM M M' -> M' p <> None -> M p <> None.
Proof.
  intros M M' p Hunf Hne.
  destruct (Hunf p) as [[H0 H1]|[P0 [P1 [H0 [H1 _]]]]]; congruence.
Qed.

Lemma step_participants_present : forall qs s a qs' s' r,
  step (qs, s) a (qs', s') r ->
  match a with
  | Tau p => s p <> None
  | Transmit p q _ _ => s p <> None /\ s q <> None
  end.
Proof.
  intros qs s a qs' s' r Hstep.
  remember (qs, s) as src; remember (qs', s') as dst.
  revert qs s qs' s' Heqsrc Heqdst.
  induction Hstep; intros qsa sa qsb sb Heqsrc Heqdst;
    inversion Heqsrc; inversion Heqdst; subst; simpl;
    try (split; congruence); try congruence.
  pose proof (IHHstep qsa M1' qsb sb eq_refl eq_refl) as Hsub.
  destruct a as [pt|pt1 pt2 ? ?]; simpl in *.
  - exact (unfoldM_dom_some sa M1' pt H Hsub).
  - destruct Hsub as [H1 H2].
    split; [exact (unfoldM_dom_some sa M1' pt1 H H1)|exact (unfoldM_dom_some sa M1' pt2 H H2)].
Qed.

Lemma step_other_process_tau : forall qs s p qs' s' r q Q,
  step (qs, s) (Tau p) (qs', s') r ->
  q <> p ->
  s q = Some Q ->
  (forall R, Q <> p_rec R) ->
  s' q = Some Q.
Proof.
  intros qs s p qs' s' r q Q Hstep Hne Hq Hnr.
  remember (Tau p) as a; remember (qs, s) as src; remember (qs', s') as dst.
  revert qs s qs' s' Heqa Heqsrc Heqdst Hq.
  induction Hstep; intros qsa sa qsb sb Heqa Heqsrc Heqdst Hq;
    try discriminate; inversion Heqa; inversion Heqsrc; inversion Heqdst; subst;
    try (unfold s2; rewrite insert_neq by congruence; exact Hq).
  pose proof (unfoldM_lookup_nonrec sa M1' q Q H Hq Hnr) as Hq'.
  exact (IHHstep qsa M1' qsb sb eq_refl eq_refl eq_refl Hq').
Qed.

Lemma step_other_process_tx : forall qs s p1 p2 l v qs' s' r q Q,
  step (qs, s) (Transmit p1 p2 l v) (qs', s') r ->
  q <> p1 -> q <> p2 ->
  s q = Some Q ->
  (forall R, Q <> p_rec R) ->
  s' q = Some Q.
Proof.
  intros qs s p1 p2 l v qs' s' r q Q Hstep Hne1 Hne2 Hq Hnr.
  remember (Transmit p1 p2 l v) as a; remember (qs, s) as src; remember (qs', s') as dst.
  revert qs s qs' s' Heqa Heqsrc Heqdst Hq.
  induction Hstep; intros qsa sa qsb sb Heqa Heqsrc Heqdst Hq;
    try discriminate; inversion Heqa; inversion Heqsrc; inversion Heqdst; subst;
    try (unfold s2; rewrite !insert_neq by congruence; exact Hq).
  pose proof (unfoldM_lookup_nonrec sa M1' q Q H Hq Hnr) as Hq'.
  exact (IHHstep qsa M1' qsb sb eq_refl eq_refl eq_refl Hq').
Qed.

Lemma step_other_none_tau : forall qs s p qs' s' r q,
  step (qs, s) (Tau p) (qs', s') r ->
  s q = None ->
  s' q = None.
Proof.
  intros qs s p qs' s' r q Hstep Hnone.
  remember (Tau p) as a; remember (qs, s) as src; remember (qs', s') as dst.
  revert qs s qs' s' Heqa Heqsrc Heqdst Hnone.
  induction Hstep; intros qsa sa qsb sb Heqa Heqsrc Heqdst Hnone;
    try discriminate; inversion Heqa; inversion Heqsrc; inversion Heqdst; subst;
    try (unfold s2; rewrite insert_neq by congruence; exact Hnone).
  assert (Hnone' : M1' q = None).
  { destruct (H q) as [[_ H1]|[? [? [H0x _]]]]; congruence. }
  exact (IHHstep qsa M1' qsb sb eq_refl eq_refl eq_refl Hnone').
Qed.

Lemma step_other_none_tx : forall qs s p1 p2 l v qs' s' r q,
  step (qs, s) (Transmit p1 p2 l v) (qs', s') r ->
  s q = None ->
  s' q = None.
Proof.
  intros qs s p1 p2 l v qs' s' r q Hstep Hnone.
  remember (Transmit p1 p2 l v) as a; remember (qs, s) as src; remember (qs', s') as dst.
  revert qs s qs' s' Heqa Heqsrc Heqdst Hnone.
  induction Hstep; intros qsa sa qsb sb Heqa Heqsrc Heqdst Hnone;
    try discriminate; inversion Heqa; inversion Heqsrc; inversion Heqdst; subst;
    try (unfold s2; rewrite !insert_neq by congruence; exact Hnone).
  assert (Hnone' : M1' q = None).
  { destruct (H q) as [[_ H1]|[? [? [H0x _]]]]; congruence. }
  exact (IHHstep qsa M1' qsb sb eq_refl eq_refl eq_refl Hnone').
Qed.

Lemma step_end_inv : forall qs (s : session) p lz qs' s' r,
  s p = Some (p_end lz) ->
  ~ step (qs, s) (Tau p) (qs', s') r.
Proof.
  intros qs s p lz qs' s' r Hp Hstep.
  remember (Tau p) as a; remember (qs, s) as src; remember (qs', s') as dst.
  revert qs s qs' s' Heqa Heqsrc Heqdst Hp.
  induction Hstep; intros qsa sa qsb sb Heqa Heqsrc Heqdst Hp;
    try discriminate; inversion Heqa; inversion Heqsrc; inversion Heqdst; subst;
    try congruence.
  pose proof (unfoldM_lookup_nonrec sa M1' p (p_end lz) H Hp ltac:(intros R Heq; discriminate)) as Hp'.
  exact (IHHstep qsa M1' qsb sb eq_refl eq_refl eq_refl Hp').
Qed.

Lemma step_send_tau_inv : forall qs (s : session) p q l e P qs' s' r,
  s p = Some (p_send q l e P) ->
  ~ step (qs, s) (Tau p) (qs', s') r.
Proof.
  intros qs s p q l e P qs' s' r Hp Hstep.
  remember (Tau p) as a; remember (qs, s) as src; remember (qs', s') as dst.
  revert qs s qs' s' Heqa Heqsrc Heqdst Hp.
  induction Hstep; intros qsa sa qsb sb Heqa Heqsrc Heqdst Hp;
    try discriminate; inversion Heqa; inversion Heqsrc; inversion Heqdst; subst;
    try congruence.
  pose proof (unfoldM_lookup_nonrec sa M1' p (p_send q l e P) H Hp ltac:(intros R Heq; discriminate)) as Hp'.
  exact (IHHstep qsa M1' qsb sb eq_refl eq_refl eq_refl Hp').
Qed.

Lemma step_recv_tau_inv : forall qs (s : session) p q lQ qs' s' r,
  s p = Some (p_recv q lQ) ->
  ~ step (qs, s) (Tau p) (qs', s') r.
Proof.
  intros qs s p q lQ qs' s' r Hp Hstep.
  remember (Tau p) as a; remember (qs, s) as src; remember (qs', s') as dst.
  revert qs s qs' s' Heqa Heqsrc Heqdst Hp.
  induction Hstep; intros qsa sa qsb sb Heqa Heqsrc Heqdst Hp;
    try discriminate; inversion Heqa; inversion Heqsrc; inversion Heqdst; subst;
    try congruence.
  pose proof (unfoldM_lookup_nonrec sa M1' p (p_recv q lQ) H Hp ltac:(intros R Heq; discriminate)) as Hp'.
  exact (IHHstep qsa M1' qsb sb eq_refl eq_refl eq_refl Hp').
Qed.

Lemma step_tx_from_nonrec : forall qs s p q l v qs' s' r P Q,
  step (qs, s) (Transmit p q l v) (qs', s') r ->
  s p = Some P -> s q = Some Q ->
  (forall R, P <> p_rec R) -> (forall R, Q <> p_rec R) ->
  exists e P' lQ, P = p_send q l e P' /\ Q = p_recv p lQ.
Proof.
  intros qs s p q l v qs' s' r P Q Hstep Hp Hq HnrP HnrQ.
  remember (Transmit p q l v) as a; remember (qs, s) as src; remember (qs', s') as dst.
  revert qs s qs' s' Heqa Heqsrc Heqdst Hp Hq.
  induction Hstep; intros qsa sa qsb sb Heqa Heqsrc Heqdst Hp Hq;
    try discriminate; inversion Heqa; inversion Heqsrc; inversion Heqdst; subst.
  - exists e, P0, lQ; split; congruence.
  - exists e, P0, lQ; split; congruence.
  - pose proof (unfoldM_lookup_nonrec sa M1' p P H Hp HnrP) as Hp'.
    pose proof (unfoldM_lookup_nonrec sa M1' q Q H Hq HnrQ) as Hq'.
    exact (IHHstep qsa M1' qsb sb eq_refl eq_refl eq_refl Hp' Hq').
Qed.

Lemma multistep_unfoldM_source : forall qs M M' la end_state pi,
  unfoldM M M' ->
  multistep (qs, M') la end_state pi ->
  (la = nil /\ equivalent M' (snd end_state) /\ fst end_state = qs /\ pi = 1%R) \/
  multistep (qs, M) la end_state pi.
Proof.
  intros qs M M' la end_state pi Hunf Hms.
  inversion Hms as [? ? s' Heq|? [qs2 s2] ? r1 r2 a la0 Hstep Htail]; subst.
  - left; simpl; split; [reflexivity|split; [assumption|split; reflexivity]].
  - right; eapply ms_step; [eapply Congr; [exact Hunf|exact Hstep]|exact Htail].
Qed.

