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
Require Export StateSpecHelpers QOWSpec.

(* Require the example modules qualified (without polluting the namespace with
   overlapping local names like [P_A], [P_B], [P_E], [P_S], [H], [CNOT]). *)
Require ExamplesHelpers.
Require QuantumTeleportation.
Require QuantumGateTeleportation.
Require SecretSharing.
Require BitCommitment.
Require KeyDistribution.

Open Scope nat_scope.

(** ** 1. Specification Helpers

    The pure quantum-state accessors ([qstate_map], [qstate_dim], [qstate_vec]),
    computational-basis wire indexing/permutation helpers ([bit_at],
    [bits_to_nat_aux], [bits_to_nat], [perm_vec]), pure-qubit appending helpers
    ([kron_right_vec], [append_qubits_vec]), and state-correspondence relations
    ([appends_qubit_state], [wire_perm_equiv_rel]) are defined in
    [StateSpecHelpers] and re-exported here alongside [QOWSpec.QOW].
*)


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
  @uc_eval N (SQIR.useq (SQIR.useq (SQIR.H iB) (SQIR.CNOT iA iB)) (SQIR.H iB)).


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

    **Note on [QOWSpec.QOW]:**
    [KeyDistribution] is parameterized over any module [Q : QOW] satisfying
    the axiomatic [multistep] specification in [QOWSpec]. Calling
    [KeyDistribution.MakeKeyDistribution Q] yields [KD.key_distribution k0 k1]
    whose [qow k] calls prepare normalized pure single-qubit states
    [Q.qow_state k].

    **Input compatibility:**
      - [KD.key_distribution k0 k1] consumes *no* input qubits, so *every*
        well-formed [starting_qstate] of *any* dimension [N >= 0] is compatible.

    **Functional correctness (Honest Completeness + Output State & Framing):**
      - Because [Seller] prepares 4 identical copies of [Q.qow_state k0] and
        4 identical copies of [Q.qow_state k1], every SWAP test
        ([KeyDistribution.QS]) between two copies of the same pure state
        deterministically measures [false] (pass). Hence [Verif] always sends
        [KeyDistribution.l_ok] to [Env] and never sends
        [KeyDistribution.l_abort].
      - All SWAP-test ancillas are measured, leaving:
          * all [N] original spectator qubits undisturbed at their original
            owners and wire indices [0 .. N - 1]; and
          * 8 fresh key qubits at wires [N .. N + 7] (4 owned by [Buyer] and
            4 owned by [Verif]) in the product state
            [starting_qstate ⊗ |Q.qow_state k0>^⊗4 ⊗ |Q.qow_state k1>^⊗4] up to
            permutation of the 8 key wires and global phase.
*)
Module KeyDistributionSpec (Q : QOW).

  Module KD := KeyDistribution.MakeKeyDistribution Q.

  Definition KeyDistribution_correct_spec : Prop :=
    forall (starting_qstate : quantum_state) (end_state : state)
           (k0 k1 : list bool) (actions : list action) (pi : R),
      multistep (starting_qstate, KD.key_distribution k0 k1)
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
              (Q.qow_state k0 :: Q.qow_state k0 :: Q.qow_state k0 :: Q.qow_state k0 ::
               Q.qow_state k1 :: Q.qow_state k1 :: Q.qow_state k1 :: Q.qow_state k1 :: nil))).

End KeyDistributionSpec.
