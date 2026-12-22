(** * Shared Quantum-State and Wire-Permutation Specification Helpers
    ==================================================================

    This file factors out pure state accessors, computational-basis wire
    indexing/permutation helpers, pure-qubit appending helpers, and relational
    correspondence predicates shared between:
      - [QOWSpec] (the axiomatic [multistep] interface [Module Type QOW] for
        the quantum one-way function in [KeyDistribution]); and
      - [CorrectnessSpecs] (the redesigned arbitrary-input-state functional
        correctness statements for all five QuEST protocol case studies).

    Keeping these helpers in a standalone module avoids circular dependencies
    between [QOWSpec], [KeyDistribution], and [CorrectnessSpecs].
*)

From SQIR Require Import SQIR UnitaryOps.
Require Import Reals Nat Bool List Lia.
Require Import Automation FMap header Primitives Process.
(* Keep [nat_scope] local so importing this module does not override scopes
   in downstream developments. *)
Local Open Scope nat_scope.


(** ** 0. Ray Equivalence and State-Vector Dimension Transport *)

(* Equality of rays permits both normalization and global phase. *)
Definition ray_equiv {m n : nat} (v w : Matrix m n) : Prop :=
  exists c : Complex.C, c <> Complex.C0 /\ v = (c .* w)%M.

Lemma ray_equiv_refl : forall m n (v : Matrix m n), @ray_equiv m n v v.
Proof.
  intros; exists Complex.C1; split; [nonzero|symmetry; apply Mscale_1_l].
Qed.

Lemma ray_equiv_trans : forall m n (u v w : Matrix m n),
  @ray_equiv m n u v -> @ray_equiv m n v w -> @ray_equiv m n u w.
Proof.
  intros m n u v w [a [Ha Hu]] [b [Hb Hv]].
  exists (a * b)%C; split; [apply Cmult_neq_0; assumption|].
  rewrite Hu, Hv, Mscale_assoc. reflexivity.
Qed.

Lemma ray_equiv_sym : forall m n (v w : Matrix m n),
  @ray_equiv m n v w -> @ray_equiv m n w v.
Proof.
  intros m n v w [c [Hc Heq]].
  exists (/ c)%C; split.
  - intro Hzero; apply Hc; exact (proj1 (Cinv_eq_0_iff c) Hzero).
  - rewrite Heq, Mscale_assoc, Cinv_l by exact Hc.
    symmetry; apply Mscale_1_l.
Qed.

Lemma ray_equiv_linear : forall m n p (A : Matrix m n) (v w : Matrix n p),
  @ray_equiv n p v w -> @ray_equiv m p (A × v)%M (A × w)%M.
Proof.
  intros m n p A v w [c [Hc Heq]]. exists c; split; [exact Hc|].
  rewrite Heq. apply Mscale_mult_dist_r.
Qed.

Lemma ray_equiv_kron : forall m n p q
    (v w : Matrix m n) (a b : Matrix p q),
  @ray_equiv m n v w -> @ray_equiv p q a b ->
  @ray_equiv (m * p) (n * q) (v ⊗ a)%M (w ⊗ b)%M.
Proof.
  intros m n p q v w a b [c [Hc Hv]] [d [Hd Ha]].
  exists (c * d)%C; split; [apply Cmult_neq_0; assumption|].
  rewrite Hv, Ha, Mscale_kron_dist_l, Mscale_kron_dist_r, Mscale_assoc.
  reflexivity.
Qed.

Lemma transport_state_vector_value : forall n m (Hnm : n = m)
    (v : state_vector n), transport_state_vector Hnm v = v.
Proof. intros n m Hnm v; destruct Hnm; reflexivity. Qed.


(** ** 1. Quantum State Accessors

    Convenience projections into [Primitives.quantum_state], which bundles:
      - a well-formed ownership map [finite_map qubit_reference (participant * nat)]
        mapping each live qubit reference to its owning participant and unique
        in-bounds wire index in [0 .. N - 1]; and
      - a well-formed, unit-norm [state_vector N] of dimension [2^N x 1].
*)

Definition qstate_map (qs : quantum_state)
    : finite_map qubit_reference (participant * nat) :=
  proj1_sig (projT1 qs).

Definition qstate_dim (qs : quantum_state) : nat :=
  Datatypes.length (elems qubit_reference (participant * nat) (qstate_map qs)).

Definition qstate_vec (qs : quantum_state) : state_vector (qstate_dim qs) :=
  proj1_sig (projT2 qs).


(** ** 2. Computational-Basis Wire Indexing and Wire Permutations

    SQIR / QuantumLib uses big-endian qubit wire ordering: in an [N]-qubit
    register, wire [0] is the leftmost tensor factor (most significant bit,
    weight [2^(N - 1)]) and wire [N - 1] is the rightmost tensor factor
    (least significant bit, weight [2^0]).

    Consistent with [Primitives.remove_measured_wire_operator]:
      - [bit_at N r i] extracts the boolean value of wire [i] in basis index [r].
      - [bits_to_nat N f] reconstructs the basis index in [0 .. 2^N - 1] from
        a wire assignment [f : nat -> bool].
*)

Definition bit_at (N r i : nat) : bool :=
  Nat.testbit r (N - 1 - i).

Fixpoint bits_to_nat_aux (k : nat) (f : nat -> bool) : nat :=
  match k with
  | 0 => 0
  | S k' => 2 * bits_to_nat_aux k' f + (if f k' then 1 else 0)
  end.

Definition bits_to_nat (N : nat) (f : nat -> bool) : nat :=
  bits_to_nat_aux N f.

(** [perm_vec dst_of v] permutes the wires of an [N]-qubit state vector [v]
    according to a wire map [dst_of : nat -> nat] sending each initial wire
    index [i] to its final wire index [dst_of i].

    Specifically, if [v = sum_f alpha_f |f>], then for every final basis
    bitstring [g] (with index [r]), the amplitude of [|g>] in [perm_vec dst_of v]
    equals the amplitude of [|fun i => g (dst_of i)>] in [v].

    Because this acts linearly on the entire [2^N]-dimensional state vector,
    it automatically preserves arbitrary entanglement between the protocol's
    qubits and all spectator qubits.
*)
Definition perm_vec {N : nat} (dst_of : nat -> nat) (v : state_vector N)
    : state_vector N :=
  fun r c =>
    if (r <? 2 ^ N) && (c =? 0) then
      v (bits_to_nat N (fun i => bit_at N r (dst_of i))) 0
    else
      Complex.C0.


(** ** 3. Appending Pure Single-Qubit States to an Arbitrary Register

    When a protocol allocates fresh qubits and prepares pure 1-qubit states on
    them without disturbing the existing [n]-qubit register, the combined
    [(S n)]-qubit state is [v ⊗ q]. Defining this entrywise yields exact
    definitional type [state_vector (S n)] (avoiding [2^n * 2] vs [2^(S n)]
    dimension casts).
*)

Definition kron_right_vec {n : nat} (v : state_vector n) (q : state_vector 1)
    : state_vector (S n) :=
  fun r c =>
    if (r <? 2 ^ (S n)) && (c =? 0) then
      Complex.Cmult (v (r / 2) 0) (q (r mod 2) 0)
    else
      Complex.C0.

Fixpoint append_qubits_vec {n : nat} (v : state_vector n)
    (qs : list (state_vector 1)) : state_vector (n + Datatypes.length qs) :=
  match qs as l return state_vector (n + Datatypes.length l) with
  | nil =>
      transport_state_vector (eq_sym (Nat.add_0_r n)) v
  | q :: qs' =>
      transport_state_vector (eq_sym (Nat.add_succ_r n (Datatypes.length qs')))
        (append_qubits_vec (kron_right_vec v q) qs')
  end.


(** ** 4. Relational State-Extension and Wire-Permutation Correspondences *)

(** [appends_qubit_state qs p q psi qs'] states that [qs'] is obtained from
    [qs] by allocating a fresh qubit reference [q] owned by participant [p] at
    the new rightmost wire index [qstate_dim qs], initializing it in the pure
    single-qubit state [psi], and leaving every pre-existing qubit reference,
    owner, wire index, and amplitude untouched (up to global phase [ray_equiv]).

    This generalizes [Primitives.add_new_qubit] from [∣0⟩] to an arbitrary
    single-qubit state [psi : state_vector 1] without requiring callers to
    commit to a specific proof object inside the [quantum_state] sigma type.
*)
Definition appends_qubit_state
    (qs : quantum_state) (p : participant) (q : qubit_reference)
    (psi : state_vector 1) (qs' : quantum_state) : Prop :=
  ~ In q (map fst (elems qubit_reference (participant * nat) (qstate_map qs))) /\
  exists (Hdim : qstate_dim qs' = S (qstate_dim qs)),
    qstate_map qs' q = Some (p, qstate_dim qs) /\
    (forall r, r <> q -> qstate_map qs' r = qstate_map qs r) /\
    @ray_equiv (2 ^ (S (qstate_dim qs))) 1
      (transport_state_vector Hdim (qstate_vec qs'))
      (kron_right_vec (qstate_vec qs) psi).

(** [wire_perm_equiv_rel base_qm s_from s_to] relates two machine states
    [s_from] and [s_to] up to:
      1. session unfolding ([unfoldM (snd s_from) (snd s_to)]);
      2. equal total register dimension;
      3. a covariant wire map [perm : nat -> nat] sending each wire index in
         [s_from] to the corresponding wire index of the same qubit reference in
         [s_to], while preserving every pre-existing spectator qubit's owner;
      4. fixing every wire index already present in [base_qm] ([perm i = i]),
         so only qubits allocated after [base_qm] may be reordered; and
      5. equivalence of the state vectors up to global phase ([ray_equiv]) and
         [perm_vec perm].

    Using the covariant direction ([perm i_from = i_to] with
    [vec_to ~ perm_vec perm vec_from]) matches [perm_vec] and
    lets sequential wire permutations compose directly without inversion.
*)
Definition wire_perm_equiv_rel
    (base_qm : finite_map qubit_reference (participant * nat))
    (s_from s_to : state) : Prop :=
  unfoldM (snd s_from) (snd s_to) /\
  exists (Hdim : qstate_dim (fst s_to) = qstate_dim (fst s_from))
         (perm : nat -> nat),
    (forall r owner i,
       base_qm r = Some (owner, i) -> perm i = i) /\
    (forall r,
       (qstate_map (fst s_from) r = None /\ qstate_map (fst s_to) r = None) \/
       (exists owner i_from i_to,
          qstate_map (fst s_from) r = Some (owner, i_from) /\
          qstate_map (fst s_to) r = Some (owner, i_to) /\
          perm i_from = i_to)) /\
    @ray_equiv (2 ^ qstate_dim (fst s_from)) 1
      (transport_state_vector Hdim (qstate_vec (fst s_to)))
      (perm_vec perm (qstate_vec (fst s_from))).
