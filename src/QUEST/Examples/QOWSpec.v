(** * Axiomatic [multistep] Specification of the Quantum One-Way Function ([QOW])
    ==========================================================================

    This file defines [Module Type QOW], an abstract interface specifying the
    typing and multi-step operational semantics of the quantum one-way function
    constructor [qow] used in [KeyDistribution].

    **Why [multistep] (and NOT single-step [step])?**
    In QuEST, [Process.step] is a closed [Inductive] relation over the closed
    [Process.process] AST, where [Process.New] is the only rule that increases
    the register dimension by 1 — and it always initializes the fresh wire to
    [∣0⟩] via [Primitives.add_new_qubit]. Consequently, asserting a single-step
    axiom that prepares an arbitrary non-[∣0⟩] state [qow_state k] would be
    unsound (contradicting inversion on [step]).

    **Why [Module Type QOW] with [multistep] is sound:**
    Packaging [qow] and [qow_state] as abstract members of a Coq [Module Type]
    avoids polluting the global context with top-level axioms while remaining
    realizable by concrete QuEST macros (e.g., [p_newq] followed by a finite
    Clifford+T single-qubit gate sequence over [UH], [US], and [UT]).

    **Why both [qow_multistep] and [qow_multistep_elim] are included:**
      - [qow_multistep] gives the *forward* direction needed by progress and
        liveness proofs: when [p] is at [qow k cont], it can execute locally
        using [Tau p] steps (with probability [1%R]) to append a fresh qubit
        in state [qow_state k].
      - [qow_multistep_elim] gives the *backward / interleaving elimination*
        direction needed by functional correctness proofs: given *any*
        terminating [multistep] trace starting with [s p = Some (qow k cont)],
        the [qow] execution can be pulled to the front without changing the
        observable [Transmit] actions, leaving a terminating trace from the
        post-[qow] state whose final state matches the original end state via
        [wire_perm_equiv_rel] (allowing concurrent [p_newq] calls by other
        participants to swap newly allocated wire indices while fixing every
        wire index already present in [qs]).
*)

Require Import Reals Nat Bool List.
Require Import Automation FMap header Primitives Process Typechecking.
Require Import StateSpecHelpers.

Local Open Scope nat_scope.

Module Type QOW.

  (** Abstract process constructor binding the freshly prepared key qubit at
      de Bruijn variable index [0] in [cont], matching [p_newq]. *)
  Parameter qow : list bool -> process -> process.

  (** Normalized pure single-qubit state prepared for classical key [k]. *)
  Parameter qow_state : list bool -> state_vector 1.

  (** Well-formedness (including unit norm) of every prepared key state. *)
  Axiom qow_state_wf : forall k, state_vector_wf (qow_state k).

  (** Linear typing rule: [qow k cont] extends the variable context with one
      fresh [Qubit] variable at index [0] and preserves the session type [T]. *)
  Axiom qow_typecheck : forall k cont T context,
    typecheck_process (insert_into_variable_context context Qubit) cont T ->
    typecheck_process context (qow k cont) T.

  (** Forward [multistep] semantics: starting from any state where participant
      [p] executes [qow k cont], for any fresh qubit reference [q], [p] can
      take a finite sequence of local [Tau p] steps with total probability [1%R]
      to append [q] owned by [p] in state [qow_state k] and proceed with
      [cont] with [Val (QVal q)] substituted for de Bruijn index [0]. *)
  Axiom qow_multistep :
    forall (qs : quantum_state) (s : session) (p : participant)
           (k : list bool) (cont : process) (q : qubit_reference),
      ~ In q (map fst (elems qubit_reference (participant * nat) (qstate_map qs))) ->
      s p = Some (qow k cont) ->
      exists (la : list action) (qs' : quantum_state),
        Forall (eq (Tau p)) la /\
        appends_qubit_state qs p q (qow_state k) qs' /\
        multistep (qs, s) la
          (qs', insert s p (subst_expression_in_process 0 0 (Val (QVal q)) cont))
          1%R.

  (** Backward [multistep] elimination (interleaving pull-forward): from any
      terminating execution starting with [s p = Some (qow k cont)], the [qow]
      call can be executed first on some fresh qubit [q] in state [qow_state k],
      leaving a terminating execution [la'] with the exact same set of
      *classical* [Transmit] actions whose final quantum state matches
      [end_state] up to a wire permutation [perm] and global phase ([ray_equiv]),
      fixing every surviving pre-existing spectator qubit from [qs].

      Restricting [Transmit] preservation to classical payloads ([forall qr, v <> QVal qr])
      and spectator preservation to surviving qubits of [qs] (rather than
      syntactic process equality on newly allocated or recycled references) is
      essential for realizability: because [Meas] deletes measured references
      from [qm], a trace [la] can measure a qubit [q0] (even one initially in
      [qs]) and later recycle [q0] inside [qow]; pulling [qow] forward keeps a
      fresh reference [q <> q0] live in [qm] and alpha-renames [q0 -> q] while
      preserving all classical [Transmit] actions, all surviving spectator
      qubits of [qs], and the final state vector up to [perm_vec] and global
      phase. *)
  Axiom qow_multistep_elim :
    forall (qs : quantum_state) (s : session) (p : participant)
           (k : list bool) (cont : process)
           (la : list action) (end_state : state) (pi : R),
      s p = Some (qow k cont) ->
      multistep (qs, s) la end_state pi ->
      finished (snd end_state) ->
      exists (q : qubit_reference) (qs' : quantum_state)
             (la' : list action) (end_state' : state) (pi' : R)
             (Hdim : qstate_dim (fst end_state) = qstate_dim (fst end_state'))
             (perm : nat -> nat),
        appends_qubit_state qs p q (qow_state k) qs' /\
        (forall p' q' l v,
           (forall qr, v <> QVal qr) ->
           (In (Transmit p' q' l v) la <-> In (Transmit p' q' l v) la')) /\
        finished (snd end_state') /\
        (forall w, w < qstate_dim (fst end_state') -> perm w < qstate_dim (fst end_state')) /\
        (forall r owner idx,
           qstate_map qs r = Some (owner, idx) ->
           qstate_map (fst end_state') r = Some (owner, idx) ->
           qstate_map (fst end_state) r = Some (owner, idx) /\ perm idx = idx) /\
        @ray_equiv (2 ^ qstate_dim (fst end_state')) 1
          (transport_state_vector Hdim (qstate_vec (fst end_state)))
          (perm_vec perm (qstate_vec (fst end_state'))) /\
        multistep
          (qs', insert s p (subst_expression_in_process 0 0 (Val (QVal q)) cont))
          la' end_state' pi'.

End QOW.
