(** * Functional Correctness Specifications for Arbitrary Compatible Input States
    ==========================================================================

    This file defines reusable specification helpers and redesigned functional
    correctness statements for all five QuEST protocol case studies:
      1. Quantum Teleportation ([QuantumTeleportation.quantum_teleportation])
      2. Quantum Gate Teleportation ([QuantumGateTeleportation.gate_teleportation])
      3. Quantum Secret Sharing ([SecretSharing.secret_sharing])
      4. Quantum Bit Commitment ([BitCommitment.bit_commitment])
      5. Quantum Key Distribution ([KeyDistribution.key_distribution])

    **Motivation (Beyond Minimal Input States):**
    Earlier functional correctness theorems ([QTCorrectness.QuantumTeleportation_correct]
    and [QGTCorrectness.QuantumGateTeleportation_correct]) restricted the initial
    quantum state to the minimal register containing only the protocol's own input
    qubits at fixed wire indices (e.g., [length = 1] with [q] at wire [0], or
    [length = 2] with [qA, qB] at wires [0, 1]).

    In contrast, a realistic multiparty quantum session executes inside an
    *arbitrary compatible global quantum state* of dimension [N]:
      - The register may contain arbitrarily many *spectator* (environment/ancilla)
        qubits owned by any participants.
      - The protocol's input qubits may sit at *arbitrary distinct wire indices*
        [< N] and may be *arbitrarily entangled* with the spectator qubits.
      - Whenever the protocol measures an input qubit, [Primitives.measure_qubit]
        removes that wire and shifts all higher wire indices down by 1 via
        [Primitives.remove_and_reindex_qubit_map]. Consequently, the final
        [N]-qubit state vector is related to the initial state vector by a
        *wire permutation* induced by the initial and final ownership maps.

    All specifications below are stated as named [Prop] definitions so that
    individual proof developments can prove them directly (e.g.,
    [Theorem QuantumTeleportation_correct : QuantumTeleportation_correct_spec.])
    without introducing any [Admitted] proofs or new axioms into the codebase.
*)

From SQIR Require Import SQIR UnitaryOps.
Require Import Reals Nat Bool List Lia.
Require Import Automation FMap header Primitives Process.
Require Import FunctionalCorrectnessHelpers.

(* Require the example modules qualified (without polluting the namespace with
   overlapping local names like [P_A], [P_B], [P_E], [P_S], [H], [CNOT]). *)
Require ExamplesHelpers.
Require QuantumTeleportation.
Require QuantumGateTeleportation.
Require SecretSharing.
Require BitCommitment.
Require KeyDistribution.

Open Scope nat_scope.

(** ** 1. Specification Helpers *)

(** *** 1.1 Quantum State Accessors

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


(** *** 1.2 Computational-Basis Wire Indexing and Wire Permutations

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


(** *** 1.3 Appending Pure Single-Qubit States to an Arbitrary Register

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


(** *** 1.4 Qubit Ownership Map Correspondences

    These predicates relate the initial and final ownership maps across an
    arbitrary [N]-qubit register without hardcoding [N] or specific wire indices.
*)

(** [teleport_wire_correspondence qm_in qm_out q_in q_out dst_of] states that:
      1. The total register dimension is unchanged ([|qm_out| = |qm_in|]).
      2. [dst_of] maps the initial wire index of the consumed input qubit [q_in]
         (owned by [Env]) to the final wire index of the reconstructed output
         qubit [q_out] (also owned by [Env]).
      3. Every spectator qubit [r <> q_in] keeps its exact owner, and [dst_of]
         maps its initial wire index to its final wire index.
      4. No stray qubits are left behind: every qubit in [qm_out] is either
         [q_out] or a pre-existing spectator [r <> q_in] from [qm_in].
*)
Definition teleport_wire_correspondence
    (qm_in qm_out : finite_map qubit_reference (participant * nat))
    (q_in q_out : qubit_reference) (dst_of : nat -> nat) : Prop :=
  Datatypes.length (elems _ _ qm_out) = Datatypes.length (elems _ _ qm_in) /\
  (forall i_in i_out,
     qm_in q_in = Some (ExamplesHelpers.Env, i_in) ->
     qm_out q_out = Some (ExamplesHelpers.Env, i_out) ->
     dst_of i_in = i_out) /\
  (forall r, r <> q_in ->
     (qm_in r = None /\ (r <> q_out -> qm_out r = None)) \/
     (exists owner i_in i_out,
        qm_in r = Some (owner, i_in) /\
        qm_out r = Some (owner, i_out) /\
        dst_of i_in = i_out)).


(** *** 1.5 Lifted N-Qubit Operators

    [cz_on_wires N iA iB] is the [2^N x 2^N] unitary matrix of a Controlled-Z
    gate acting on arbitrary distinct wires [iA, iB < N] and as the identity on
    all remaining [N - 2] spectator wires, defined directly via SQIR's [uc_eval].
*)

Definition cz_on_wires (N iA iB : nat) : Square (2 ^ N) :=
  @uc_eval N (SQIR.seq (SQIR.seq (SQIR.H iB) (SQIR.CNOT iA iB)) (SQIR.H iB)).


(** ** 2. Redesigned Functional Correctness Statements *)

(** *** 2.1 Quantum Teleportation

    **Input compatibility:**
      - [starting_qstate] may have *any* dimension [N >= 1] and *any* state
        vector (including arbitrary entanglement between [q] and the remaining
        [N - 1] spectator qubits).
      - [q] is owned by [Env] at any wire index [i < N].

    **Functional correctness:**
      - Upon reaching any finished [end_state], [Env] terminates holding a
        output qubit reference [q_out] at some wire [i_out < N].
      - The register dimension is preserved ([N]), all [N - 1] spectators keep
        their owners, and [dst_of] tracks [q -> q_out] and [r -> r].
      - The final [N]-qubit state vector is equivalent up to global phase
        ([ray_equiv]) to [perm_vec dst_of (qstate_vec starting_qstate)] — i.e.,
        the exact quantum state of [q] (including all entanglement with the
        rest of the register) has been faithfully teleported onto [q_out].
*)
Definition QuantumTeleportation_correct_spec : Prop :=
  forall (starting_qstate : quantum_state) (end_state : state)
         (q : qubit_reference) (i : nat) (actions : list action) (pi : R),
    multistep (starting_qstate, QuantumTeleportation.quantum_teleportation q)
      actions end_state pi ->
    finished (snd end_state) ->
    qstate_map starting_qstate q = Some (ExamplesHelpers.Env, i) ->
    exists (q_out : qubit_reference) (i_out : nat) (dst_of : nat -> nat)
           (Hdim : qstate_dim (fst end_state) = qstate_dim starting_qstate),
      snd end_state ExamplesHelpers.Env = Some (p_end (Val (QVal q_out) :: nil)) /\
      qstate_map (fst end_state) q_out = Some (ExamplesHelpers.Env, i_out) /\
      teleport_wire_correspondence
        (qstate_map starting_qstate) (qstate_map (fst end_state)) q q_out dst_of /\
      @ray_equiv (2 ^ qstate_dim starting_qstate) 1
        (transport_state_vector Hdim (qstate_vec (fst end_state)))
        (perm_vec dst_of (qstate_vec starting_qstate)).


(** *** 2.2 Quantum Gate Teleportation (Distributed CZ)

    **Input compatibility:**
      - [starting_qstate] may have *any* dimension [N >= 2] and *any* state
        vector (including arbitrary entanglement between [qA], [qB], and the
        remaining [N - 2] spectator qubits).
      - Distinct references [qA <> qB] are owned by [Env] at arbitrary distinct
        wire indices [iA, iB < N].

    **Functional correctness:**
      - Unlike standard teleportation, [qA] and [qB] are *never measured* —
        only the two fresh Bell ancillas allocated at wires [>= N] are measured.
        Consequently, the entire ownership map (including all wire indices of
        [qA], [qB], and all [N - 2] spectators) is preserved identically.
      - The final [N]-qubit state vector is equivalent up to global phase
        ([ray_equiv]) to applying [cz_on_wires N iA iB] to the initial state
        vector.
*)
Definition QuantumGateTeleportation_correct_spec : Prop :=
  forall (starting_qstate : quantum_state) (end_state : state)
         (qA qB : qubit_reference) (iA iB : nat) (actions : list action) (pi : R),
    multistep (starting_qstate, QuantumGateTeleportation.gate_teleportation qA qB)
      actions end_state pi ->
    finished (snd end_state) ->
    qA <> qB ->
    qstate_map starting_qstate qA = Some (ExamplesHelpers.Env, iA) ->
    qstate_map starting_qstate qB = Some (ExamplesHelpers.Env, iB) ->
    exists (Hdim : qstate_dim (fst end_state) = qstate_dim starting_qstate),
      equivalent (qstate_map (fst end_state)) (qstate_map starting_qstate) /\
      @ray_equiv (2 ^ qstate_dim starting_qstate) 1
        (transport_state_vector Hdim (qstate_vec (fst end_state)))
        (Mmult (cz_on_wires (qstate_dim starting_qstate) iA iB)
               (qstate_vec starting_qstate)).


(** *** 2.3 Quantum Secret Sharing (GHZ-Based 3-Party Teleportation)

    **Input compatibility:**
      - [starting_qstate] may have *any* dimension [N >= 1] and *any* state
        vector (including arbitrary entanglement between [q] and the remaining
        [N - 1] spectator qubits).
      - [q] is owned by [Env] at any wire index [i < N].

    **Functional correctness:**
      - Source prepares a 3-qubit GHZ state [(a, b, c)]; Alice measures [q] and
        [a], Bob measures [b], and Charlie reconstructs the secret on [c] using
        Alice's and Bob's classical bits before returning [c] to [Env].
      - Net register dimension is unchanged ([+3 - 3 = 0]), all [N - 1]
        spectators keep their owners, and the final [N]-qubit state equals (up
        to global phase) [perm_vec dst_of (qstate_vec starting_qstate)].
*)
Definition SecretSharing_correct_spec : Prop :=
  forall (starting_qstate : quantum_state) (end_state : state)
         (q : qubit_reference) (i : nat) (actions : list action) (pi : R),
    multistep (starting_qstate, SecretSharing.secret_sharing q)
      actions end_state pi ->
    finished (snd end_state) ->
    qstate_map starting_qstate q = Some (ExamplesHelpers.Env, i) ->
    exists (q_out : qubit_reference) (i_out : nat) (dst_of : nat -> nat)
           (Hdim : qstate_dim (fst end_state) = qstate_dim starting_qstate),
      snd end_state ExamplesHelpers.Env = Some (p_end (Val (QVal q_out) :: nil)) /\
      qstate_map (fst end_state) q_out = Some (ExamplesHelpers.Env, i_out) /\
      teleport_wire_correspondence
        (qstate_map starting_qstate) (qstate_map (fst end_state)) q q_out dst_of /\
      @ray_equiv (2 ^ qstate_dim starting_qstate) 1
        (transport_state_vector Hdim (qstate_vec (fst end_state)))
        (perm_vec dst_of (qstate_vec starting_qstate)).


(** *** 2.4 Quantum Bit Commitment

    **Input compatibility:**
      - [BitCommitment.bit_commitment x xs g] consumes *no* input qubits, so
        *every* well-formed [starting_qstate] of *any* dimension [N >= 0] is
        compatible.

    **Functional correctness (Honest Completeness + Spectator Framing):**
      - For any committed bit [x], random encoding string [xs], and Bob's guess
        [g], every terminating execution of the honest protocol sends
        [BitCommitment.verified] (label [0]) to [Env] and never sends
        [BitCommitment.notVerified] (label [1]).
      - All [2 * length xs] allocated qubits are measured before termination,
        so the initial ownership map (all [N] spectator qubits and their wire
        indices) and the [N]-qubit state vector are completely preserved.
*)
Definition BitCommitment_correct_spec : Prop :=
  forall (starting_qstate : quantum_state) (end_state : state)
         (x : bool) (xs : list bool) (g : bool) (actions : list action) (pi : R),
    multistep (starting_qstate, BitCommitment.bit_commitment x xs g)
      actions end_state pi ->
    finished (snd end_state) ->
    In (Transmit ExamplesHelpers.Bob ExamplesHelpers.Env
          BitCommitment.verified (Primitives.Bool false)) actions /\
    ~ In (Transmit ExamplesHelpers.Bob ExamplesHelpers.Env
            BitCommitment.notVerified (Primitives.Bool false)) actions /\
    exists (Hdim : qstate_dim (fst end_state) = qstate_dim starting_qstate),
      equivalent (qstate_map (fst end_state)) (qstate_map starting_qstate) /\
      @ray_equiv (2 ^ qstate_dim starting_qstate) 1
        (transport_state_vector Hdim (qstate_vec (fst end_state)))
        (qstate_vec starting_qstate).


(** *** 2.5 Quantum Key Distribution (with Verification)

    **Note on [KeyDistribution.qow]:**
    In [KeyDistribution.v], the quantum one-way function [qow] is currently an
    abstract [Parameter] without operational [step] rules. To prove functional
    correctness, [qow] must be instantiated (or axiomatized operationally) as a
    pure single-qubit state-preparation routine mapping each classical key
    [k : list bool] to a normalized 1-qubit state [psi k : state_vector 1]
    appended to the register (just as [p_newq] followed by single-qubit gates).

    **Input compatibility:**
      - [KeyDistribution.key_distribution k0 k1] consumes *no* input qubits, so
        *every* well-formed [starting_qstate] of *any* dimension [N >= 0] is
        compatible.

    **Functional correctness (Honest Completeness + Output State & Framing):**
      - Because [Seller] prepares 4 identical copies of [psi k0] and 4 identical
        copies of [psi k1], every SWAP test ([KeyDistribution.QS]) between two
        copies of the same pure state deterministically measures [false] (pass).
        Hence [Verif] always sends [KeyDistribution.l_ok] to [Env] and never
        sends [KeyDistribution.l_abort].
      - All SWAP-test ancillas are measured, leaving:
          * all [N] original spectator qubits undisturbed at their original
            owners and wire indices [0 .. N - 1]; and
          * 8 fresh key qubits at wires [N .. N + 7] (4 owned by [Buyer] and
            4 owned by [Verif]) in the product state
            [starting_qstate ⊗ |psi k0>^⊗4 ⊗ |psi k1>^⊗4] up to permutation of
            the 8 key wires and global phase.
*)
Definition KeyDistribution_correct_spec
    (psi : list bool -> state_vector 1) : Prop :=
  forall (starting_qstate : quantum_state) (end_state : state)
         (k0 k1 : list bool) (actions : list action) (pi : R),
    multistep (starting_qstate, KeyDistribution.key_distribution k0 k1)
      actions end_state pi ->
    finished (snd end_state) ->
    In (Transmit KeyDistribution.Verif ExamplesHelpers.Env
          KeyDistribution.l_ok (Primitives.Bool false)) actions /\
    ~ In (Transmit KeyDistribution.Verif ExamplesHelpers.Env
            KeyDistribution.l_abort (Primitives.Bool false)) actions /\
    exists (Hdim : qstate_dim (fst end_state) = (qstate_dim starting_qstate + 8)%nat)
           (dst_of : nat -> nat),
      (forall r owner idx,
         qstate_map starting_qstate r = Some (owner, idx) ->
         qstate_map (fst end_state) r = Some (owner, idx) /\ dst_of idx = idx) /\
      @ray_equiv (2 ^ (qstate_dim starting_qstate + 8)) 1
        (transport_state_vector Hdim (qstate_vec (fst end_state)))
        (perm_vec dst_of
          (append_qubits_vec (qstate_vec starting_qstate)
            (psi k0 :: psi k0 :: psi k0 :: psi k0 ::
             psi k1 :: psi k1 :: psi k1 :: psi k1 :: nil))).
