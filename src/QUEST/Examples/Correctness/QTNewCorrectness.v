(** * Functional Correctness of Quantum Teleportation (Arbitrary Input States)
    ==========================================================================

    Proves [CorrectnessSpecs.QuantumTeleportation_correct_spec] with zero
    [Admitted] proofs and zero new axioms, for any well-formed input quantum
    state of any dimension [N >= 1] and any input qubit reference [q] at any
    wire index [i < N] (possibly arbitrarily entangled with [N - 1] spectators).
*)

From SQIR Require Import SQIR UnitaryOps.
Require Import Reals Nat Bool List Lia.
Require Import Automation FMap header Primitives Process ExamplesHelpers.
Require Import FunctionalCorrectnessHelpers StateSpecHelpers CorrectnessSpecs.
Require Import BasisSemantics StepSemantics.
Require QuantumTeleportation.

Local Open Scope nat_scope.

Module QT := QuantumTeleportation.

(** ** 1. Single-Qubit Phase/Bit-Flip Helpers for [apply_pauli] *)

Definition sgn_c (b : bool) : Complex.C :=
  if b then (-Complex.C1)%C else Complex.C1.

Definition qt_dst (i N w : nat) : nat :=
  if w =? i then N - 1 else shift_wire_index i w.

Lemma qt_dst_in_bounds : forall i N w, i < N -> w < N -> qt_dst i N w < N.
Proof.
  intros i N w Hi Hw; unfold qt_dst.
  destruct (w =? i) eqn:E; [lia|].
  apply Nat.eqb_neq in E.
  destruct (Nat.lt_ge_cases w i) as [Hlt|Hge].
  - rewrite shift_wire_index_lt by exact Hlt; lia.
  - rewrite shift_wire_index_gt by lia; lia.
Qed.

Lemma eval_u1_fn_app : forall l1 l2 f b,
  eval_u1_fn (l1 ++ l2) f b = eval_u1_fn l2 (eval_u1_fn l1 f) b.
Proof.
  induction l1 as [|o tl IH]; intros; simpl; auto.
Qed.

Lemma eval_u1_fn_ext : forall ops f1 f2 b,
  (forall x, f1 x = f2 x) ->
  eval_u1_fn ops f1 b = eval_u1_fn ops f2 b.
Proof.
  induction ops as [|o tl IH]; intros f1 f2 b Heq; simpl; [exact (Heq b)|].
  apply IH; intro x; destruct o; simpl; rewrite !Heq; reflexivity.
Qed.

Lemma qt_pauli_ops_spec : forall r1 r2 : bool,
  let ops :=
    if r1 then
      if r2 then OpH :: OpS :: OpS :: OpH :: OpS :: OpS :: nil
      else OpS :: OpS :: nil
    else
      if r2 then OpH :: OpS :: OpS :: OpH :: nil
      else OpH :: OpH :: nil in
  exists c : Complex.C, c <> Complex.C0 /\
    forall (f : bool -> Complex.C) (b : bool),
      eval_u1_fn ops (fun x => (sgn_c (r1 && xorb r2 x) * f (xorb r2 x))%C) b =
        (c * f b)%C.
Proof.
  intros r1 r2 ops.
  destruct r1, r2; unfold ops.
  - (* r1 = true, r2 = true : X ; Z *)
    exists Complex.C1; split; [exact C1_neq_C0|].
    intros f b.
    change (OpH :: OpS :: OpS :: OpH :: OpS :: OpS :: nil)
      with ((OpH :: OpS :: OpS :: OpH :: nil) ++ (OpS :: OpS :: nil)).
    rewrite eval_u1_fn_app, eval_u1_Z, eval_u1_X.
    destruct b; unfold sgn_c; simpl; lca.
  - (* r1 = true, r2 = false : Z *)
    exists Complex.C1; split; [exact C1_neq_C0|].
    intros f b; rewrite eval_u1_Z.
    destruct b; unfold sgn_c; simpl; lca.
  - (* r1 = false, r2 = true : X *)
    exists Complex.C1; split; [exact C1_neq_C0|].
    intros f b; rewrite eval_u1_X.
    destruct b; unfold sgn_c; simpl; lca.
  - (* r1 = false, r2 = false : I *)
    exists Complex.C1; split; [exact C1_neq_C0|].
    intros f b; rewrite eval_u1_I.
    destruct b; unfold sgn_c; simpl; lca.
Qed.

(** ** 2. Participant Stage Automata *)

Inductive S_stage :=
| S0
| S1 (xs : qubit_reference)
| S2 (xs ys : qubit_reference)
| S3 (xs ys : qubit_reference)
| S4 (xs ys : qubit_reference)
| S5 (xs ys : qubit_reference)
| S6 (xs ys : qubit_reference).

Inductive E_stage :=
| E0
| E1
| E2 (q_out : qubit_reference).

Inductive A_stage :=
| A0
| A1 (xs : qubit_reference)
| A2 (xs : qubit_reference)
| A3 (xs : qubit_reference)
| A4 (xs : qubit_reference)
| A5 (xs : qubit_reference) (r1 : bool)
| A6 (r1 r2 : bool)
| A7 (r2 : bool)
| A8.

Inductive B_stage :=
| B0
| B1 (ys : qubit_reference)
| B2 (ys : qubit_reference) (r1 : bool)
| B3 (ys : qubit_reference) (r1 r2 : bool)
| B3a (ys : qubit_reference) (r1 r2 : bool)
| B_u1 (ys : qubit_reference) (r1 r2 : bool) (done rem : list u1_op)
| B4 (ys : qubit_reference)
| B5.

Definition qt_pauli_ops (r1 r2 : bool) : list u1_op :=
  if r1 then
    if r2 then OpH :: OpS :: OpS :: OpH :: OpS :: OpS :: nil
    else OpS :: OpS :: nil
  else
    if r2 then OpH :: OpS :: OpS :: OpH :: nil
    else OpH :: OpH :: nil.

Definition proc_S (st : S_stage) : process :=
  match st with
  | S0 => QT.P_S
  | S1 xs => subst_env_proc (QVal xs :: nil) 0
      (p_newq (H (Var 1) (CNOT (Var 1) (Var 0)
        (Alice .+ QT.l_Source_A <. (Var 1) .>; (Bob .+ QT.l_Source_B <. (Var 0) .>; (p_end nil))))))
  | S2 xs ys => subst_env_proc (QVal ys :: QVal xs :: nil) 0
      (H (Var 1) (CNOT (Var 1) (Var 0)
        (Alice .+ QT.l_Source_A <. (Var 1) .>; (Bob .+ QT.l_Source_B <. (Var 0) .>; (p_end nil)))))
  | S3 xs ys => subst_env_proc (QVal ys :: QVal xs :: nil) 0
      (CNOT (Var 1) (Var 0)
        (Alice .+ QT.l_Source_A <. (Var 1) .>; (Bob .+ QT.l_Source_B <. (Var 0) .>; (p_end nil))))
  | S4 xs ys => Alice .+ QT.l_Source_A <. (Val (QVal xs)) .>;
      (Bob .+ QT.l_Source_B <. (Val (QVal ys)) .>; (p_end nil))
  | S5 _ ys => Bob .+ QT.l_Source_B <. (Val (QVal ys)) .>; (p_end nil)
  | S6 _ _ => p_end nil
  end.

Definition proc_E (q : qubit_reference) (st : E_stage) : process :=
  match st with
  | E0 => QT.P_E q
  | E1 => Bob .& QT.l_Env_B .; (p_end (Var 0 :: nil))
  | E2 q_out => p_end (Val (QVal q_out) :: nil)
  end.

Definition proc_A (q : qubit_reference) (st : A_stage) : process :=
  match st with
  | A0 => QT.P_A
  | A1 xs => Env .& QT.l_Env_A .;
      (subst_env_proc (QVal xs :: nil) 1
        (CNOT (Var 0) (Var 1) (H (Var 0) (p_measure (Var 0) (p_measure (Var 2)
          (Bob .+ QT.l_r1 <. (Var 1) .>; (Bob .+ QT.l_r2 <. (Var 0) .>; (p_end nil))))))))
  | A2 xs => CNOT (Val (QVal q)) (Val (QVal xs))
      (H (Val (QVal q)) (p_measure (Val (QVal q)) (p_measure (Val (QVal xs))
        (Bob .+ QT.l_r1 <. (Var 1) .>; (Bob .+ QT.l_r2 <. (Var 0) .>; (p_end nil))))))
  | A3 xs => H (Val (QVal q)) (p_measure (Val (QVal q)) (p_measure (Val (QVal xs))
        (Bob .+ QT.l_r1 <. (Var 1) .>; (Bob .+ QT.l_r2 <. (Var 0) .>; (p_end nil)))))
  | A4 xs => p_measure (Val (QVal q)) (p_measure (Val (QVal xs))
        (Bob .+ QT.l_r1 <. (Var 1) .>; (Bob .+ QT.l_r2 <. (Var 0) .>; (p_end nil))))
  | A5 xs r1 => p_measure (Val (QVal xs))
        (Bob .+ QT.l_r1 <. (Val (Primitives.Bool r1)) .>; (Bob .+ QT.l_r2 <. (Var 0) .>; (p_end nil)))
  | A6 r1 r2 => Bob .+ QT.l_r1 <. (Val (Primitives.Bool r1)) .>;
        (Bob .+ QT.l_r2 <. (Val (Primitives.Bool r2)) .>; (p_end nil))
  | A7 r2 => Bob .+ QT.l_r2 <. (Val (Primitives.Bool r2)) .>; (p_end nil)
  | A8 => p_end nil
  end.

Definition proc_B (st : B_stage) : process :=
  match st with
  | B0 => QT.P_B
  | B1 ys => Alice .& QT.l_r1 .; (Alice .& QT.l_r2 .;
      (QT.apply_pauli (Var 1) (Var 0) (Val (QVal ys))
        (Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil))))
  | B2 ys r1 => Alice .& QT.l_r2 .;
      (QT.apply_pauli (Val (Primitives.Bool r1)) (Var 0) (Val (QVal ys))
        (Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil)))
  | B3 ys r1 r2 =>
      QT.apply_pauli (Val (Primitives.Bool r1)) (Val (Primitives.Bool r2)) (Val (QVal ys))
        (Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil))
  | B3a ys r1 r2 =>
      IF Val (Primitives.Bool r2) THEN
        (if r1 then X (Val (QVal ys)) (Z (Val (QVal ys)) (Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil)))
         else X (Val (QVal ys)) (Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil)))
      ELSE
        (if r1 then Z (Val (QVal ys)) (Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil))
         else I (Val (QVal ys)) (Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil)))
  | B_u1 ys _ _ _ rem =>
      run_u1 rem ys (Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil))
  | B4 ys => Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil)
  | B5 => p_end nil
  end.

Lemma proc_S_nonrec : forall st R, proc_S st <> p_rec R.
Proof. intros []; simpl; discriminate. Qed.
Lemma proc_E_nonrec : forall q st R, proc_E q st <> p_rec R.
Proof. intros q []; simpl; discriminate. Qed.
Lemma proc_A_nonrec : forall q st R, proc_A q st <> p_rec R.
Proof. intros q []; simpl; discriminate. Qed.
Lemma proc_B_nonrec : forall st R, proc_B st <> p_rec R.
Proof. intros []; simpl; try discriminate; destruct rem as [|[]]; simpl; discriminate. Qed.

(** ** 3. Joint Quantum/Ownership Invariant *)

Inductive Q_stage :=
| Q_S0
| Q_S1
| Q_S2
| Q_S3
| Q_S4
| Q_A3
| Q_A4
| Q_A5 (r1 : bool)
| Q_A6 (r1 r2 : bool)
| Q_Bu1 (r1 r2 : bool) (done : list u1_op)
| Q_Done.

Definition qt_qamp (N i : nat) (v0 : state_vector N) (qst : Q_stage)
    (M : nat) (v : state_vector M) : Prop :=
  exists c : Complex.C, c <> Complex.C0 /\
  match qst with
  | Q_S0 =>
      M = N /\ forall g, amp M v g = (c * amp N v0 g)%C
  | Q_S1 =>
      M = S N /\ forall g, amp M v g = (c * (if g N then Complex.C0 else amp N v0 g))%C
  | Q_S2 =>
      M = S (S N) /\ forall g, amp M v g = (c * (if orb (g N) (g (S N)) then Complex.C0 else amp N v0 g))%C
  | Q_S3 =>
      M = S (S N) /\ forall g, amp M v g = (c * (if g (S N) then Complex.C0 else amp N v0 g))%C
  | Q_S4 =>
      M = S (S N) /\ forall g, amp M v g = (c * (if Bool.eqb (g N) (g (S N)) then amp N v0 g else Complex.C0))%C
  | Q_A3 =>
      M = S (S N) /\ forall g, amp M v g = (c * (if Bool.eqb (g N) (xorb (g i) (g (S N))) then amp N v0 g else Complex.C0))%C
  | Q_A4 =>
      M = S (S N) /\ forall g, amp M v g =
        (c * sgn_c (g i && xorb (g N) (g (S N))) * amp N v0 (upd_bit g i (xorb (g N) (g (S N)))))%C
  | Q_A5 r1 =>
      M = S N /\ forall g, amp M v g =
        (c * sgn_c (r1 && xorb (g (N - 1)%nat) (g N)) * amp N v0 (ins_bit i (xorb (g (N - 1)%nat) (g N)) g))%C
  | Q_A6 r1 r2 =>
      M = N /\ forall g, amp M v g =
        (c * sgn_c (r1 && xorb r2 (g (N - 1)%nat)) *
         amp N v0 (fun w => if w =? i then xorb r2 (g (N - 1)%nat) else g (shift_wire_index i w)))%C
  | Q_Bu1 r1 r2 done =>
      M = N /\ forall g, amp M v g =
        (c * eval_u1_fn done
               (fun x => (sgn_c (r1 && xorb r2 x) *
                 amp N v0 (fun w => if w =? i then xorb r2 x else g (shift_wire_index i w)))%C)
               (g (N - 1)%nat))%C
  | Q_Done =>
      M = N /\ forall g, amp M v g = (c * amp N v0 (fun w => g (qt_dst i N w)))%C
  end.

Definition qt_inv (qs0 : quantum_state) (q : qubit_reference) (i : nat)
    (qs : quantum_state) (s : session) : Prop :=
  let N := qstate_dim qs0 in
  let v0 := qstate_vec qs0 in
  exists (s_st : S_stage) (e_st : E_stage) (a_st : A_stage) (b_st : B_stage) (qst : Q_stage),
    (* Exact session shape *)
    s Source = Some (proc_S s_st) /\
    s Env = Some (proc_E q e_st) /\
    s Alice = Some (proc_A q a_st) /\
    s Bob = Some (proc_B b_st) /\
    (forall pt, pt <> Source -> pt <> Env -> pt <> Alice -> pt <> Bob -> s pt = None) /\
    (* Exact coupling between participant stages and Q_stage / ownership map *)
    qt_qamp N i v0 qst (qstate_dim qs) (qstate_vec qs) /\
    match qst with
    | Q_S0 => s_st = S0 /\ e_st = E0 /\ a_st = A0 /\ b_st = B0 /\
        qstate_map qs q = Some (Env, i) /\
        (forall r, r <> q -> qstate_map qs r = qstate_map qs0 r)
    | Q_S1 => exists xs, s_st = S1 xs /\ e_st = E0 /\ a_st = A0 /\ b_st = B0 /\
        qstate_map qs0 xs = None /\ xs <> q /\
        qstate_map qs xs = Some (Source, N) /\
        qstate_map qs q = Some (Env, i) /\
        (forall r, r <> q -> r <> xs -> qstate_map qs r = qstate_map qs0 r)
    | Q_S2 => exists xs ys, s_st = S2 xs ys /\ e_st = E0 /\ a_st = A0 /\ b_st = B0 /\
        qstate_map qs0 xs = None /\ qstate_map qs0 ys = None /\
        xs <> q /\ ys <> q /\ xs <> ys /\
        qstate_map qs xs = Some (Source, N) /\
        qstate_map qs ys = Some (Source, S N) /\
        qstate_map qs q = Some (Env, i) /\
        (forall r, r <> q -> r <> xs -> r <> ys -> qstate_map qs r = qstate_map qs0 r)
    | Q_S3 => exists xs ys, s_st = S3 xs ys /\ e_st = E0 /\ a_st = A0 /\ b_st = B0 /\
        qstate_map qs0 xs = None /\ qstate_map qs0 ys = None /\
        xs <> q /\ ys <> q /\ xs <> ys /\
        qstate_map qs xs = Some (Source, N) /\
        qstate_map qs ys = Some (Source, S N) /\
        qstate_map qs q = Some (Env, i) /\
        (forall r, r <> q -> r <> xs -> r <> ys -> qstate_map qs r = qstate_map qs0 r)
    | Q_S4 => exists xs ys o_q o_xs o_ys,
        qstate_map qs0 xs = None /\ qstate_map qs0 ys = None /\
        xs <> q /\ ys <> q /\ xs <> ys /\
        ((s_st = S4 xs ys /\ o_xs = Source /\ o_ys = Source /\ a_st = A0 /\ b_st = B0 /\ e_st = E0 /\ o_q = Env) \/
         (s_st = S5 xs ys /\ o_xs = Alice  /\ o_ys = Source /\ (a_st = A1 xs /\ e_st = E0 /\ o_q = Env \/ a_st = A2 xs /\ e_st = E1 /\ o_q = Alice) /\ b_st = B0) \/
         (s_st = S6 xs ys /\ o_xs = Alice  /\ o_ys = Bob    /\ (a_st = A1 xs /\ e_st = E0 /\ o_q = Env \/ a_st = A2 xs /\ e_st = E1 /\ o_q = Alice) /\ b_st = B1 ys)) /\
        qstate_map qs xs = Some (o_xs, N) /\
        qstate_map qs ys = Some (o_ys, S N) /\
        qstate_map qs q = Some (o_q, i) /\
        (forall r, r <> q -> r <> xs -> r <> ys -> qstate_map qs r = qstate_map qs0 r)
    | Q_A3 => exists xs ys o_ys,
        qstate_map qs0 xs = None /\ qstate_map qs0 ys = None /\
        xs <> q /\ ys <> q /\ xs <> ys /\
        e_st = E1 /\ a_st = A3 xs /\
        ((s_st = S5 xs ys /\ o_ys = Source /\ b_st = B0) \/
         (s_st = S6 xs ys /\ o_ys = Bob /\ b_st = B1 ys)) /\
        qstate_map qs xs = Some (Alice, N) /\
        qstate_map qs ys = Some (o_ys, S N) /\
        qstate_map qs q = Some (Alice, i) /\
        (forall r, r <> q -> r <> xs -> r <> ys -> qstate_map qs r = qstate_map qs0 r)
    | Q_A4 => exists xs ys o_ys,
        qstate_map qs0 xs = None /\ qstate_map qs0 ys = None /\
        xs <> q /\ ys <> q /\ xs <> ys /\
        e_st = E1 /\ a_st = A4 xs /\
        ((s_st = S5 xs ys /\ o_ys = Source /\ b_st = B0) \/
         (s_st = S6 xs ys /\ o_ys = Bob /\ b_st = B1 ys)) /\
        qstate_map qs xs = Some (Alice, N) /\
        qstate_map qs ys = Some (o_ys, S N) /\
        qstate_map qs q = Some (Alice, i) /\
        (forall r, r <> q -> r <> xs -> r <> ys -> qstate_map qs r = qstate_map qs0 r)
    | Q_A5 r1 => exists xs ys o_ys,
        qstate_map qs0 xs = None /\ qstate_map qs0 ys = None /\
        xs <> q /\ ys <> q /\ xs <> ys /\
        e_st = E1 /\ a_st = A5 xs r1 /\
        ((s_st = S5 xs ys /\ o_ys = Source /\ b_st = B0) \/
         (s_st = S6 xs ys /\ o_ys = Bob /\ b_st = B1 ys)) /\
        qstate_map qs xs = Some (Alice, N - 1) /\
        qstate_map qs ys = Some (o_ys, N) /\
        qstate_map qs q = None /\
        (forall r, r <> q -> r <> xs -> r <> ys ->
           qstate_map qs r = option_map (shift_qubit_index i) (qstate_map qs0 r))
    | Q_A6 r1 r2 => exists xs ys o_ys,
        qstate_map qs0 xs = None /\ qstate_map qs0 ys = None /\
        xs <> q /\ ys <> q /\ xs <> ys /\
        e_st = E1 /\
        ((s_st = S5 xs ys /\ o_ys = Source /\ b_st = B0 /\ a_st = A6 r1 r2) \/
         (s_st = S6 xs ys /\ o_ys = Bob /\
           ((a_st = A6 r1 r2 /\ b_st = B1 ys) \/
            (a_st = A7 r2 /\ b_st = B2 ys r1) \/
            (a_st = A8 /\ b_st = B3 ys r1 r2) \/
            (a_st = A8 /\ b_st = B3a ys r1 r2)))) /\
        qstate_map qs xs = None /\
        qstate_map qs ys = Some (o_ys, N - 1) /\
        qstate_map qs q = None /\
        (forall r, r <> q -> r <> xs -> r <> ys ->
           qstate_map qs r = option_map (shift_qubit_index i) (qstate_map qs0 r))
    | Q_Bu1 r1 r2 done => exists xs ys rem,
        qstate_map qs0 xs = None /\ qstate_map qs0 ys = None /\
        xs <> q /\ ys <> q /\ xs <> ys /\
        s_st = S6 xs ys /\ e_st = E1 /\ a_st = A8 /\
        b_st = B_u1 ys r1 r2 done rem /\ done ++ rem = qt_pauli_ops r1 r2 /\
        qstate_map qs xs = None /\
        qstate_map qs ys = Some (Bob, N - 1) /\
        qstate_map qs q = None /\
        (forall r, r <> q -> r <> xs -> r <> ys ->
           qstate_map qs r = option_map (shift_qubit_index i) (qstate_map qs0 r))
    | Q_Done => exists xs ys,
        qstate_map qs0 xs = None /\ qstate_map qs0 ys = None /\
        xs <> q /\ ys <> q /\ xs <> ys /\
        s_st = S6 xs ys /\ a_st = A8 /\
        ((b_st = B4 ys /\ e_st = E1 /\ qstate_map qs ys = Some (Bob, N - 1)) \/
         (b_st = B5 /\ e_st = E2 ys /\ qstate_map qs ys = Some (Env, N - 1))) /\
        qstate_map qs xs = None /\
        qstate_map qs q = None /\
        (forall r, r <> q -> r <> xs -> r <> ys ->
           qstate_map qs r = option_map (shift_qubit_index i) (qstate_map qs0 r))
    end.

(** ** 4. Helper: [unfoldM] Preservation for All QT Stages *)

Lemma qt_inv_nonrec : forall qs0 q i qs s,
  qt_inv qs0 q i qs s ->
  forall pt P, s pt = Some P -> forall R, P <> p_rec R.
Proof.
  intros qs0 q i qs s [s_st [e_st [a_st [b_st [qst [HS [HE [HA [HB [Hnone _]]]]]]]]]] pt P Hp.
  destruct (participant_dec pt Source) as [->|H1]; [rewrite HS in Hp; inversion Hp; subst; apply proc_S_nonrec|].
  destruct (participant_dec pt Env) as [->|H2]; [rewrite HE in Hp; inversion Hp; subst; apply proc_E_nonrec|].
  destruct (participant_dec pt Alice) as [->|H3]; [rewrite HA in Hp; inversion Hp; subst; apply proc_A_nonrec|].
  destruct (participant_dec pt Bob) as [->|H4]; [rewrite HB in Hp; inversion Hp; subst; apply proc_B_nonrec|].
  rewrite Hnone in Hp by assumption; discriminate.
Qed.

Lemma qt_inv_lookup_fresh : forall qs0 r,
  ~ In r (map fst (elems qubit_reference (participant * nat) (qstate_map qs0))) ->
  qstate_map qs0 r = None.
Proof.
  intros qs0 r Hni.
  destruct (qstate_map qs0 r) as [v|] eqn:E; [|reflexivity].
  exfalso; apply Hni.
  apply in_map_iff; exists (r, v); split; [reflexivity|].
  apply (proj2 (proj2 (specs _ _ (qstate_map qs0)) r v)); exact E.
Qed.

Lemma qt_inv_q_wf_lt : forall qs0 q i,
  qstate_map qs0 q = Some (Env, i) -> i < qstate_dim qs0.
Proof.
  intros; eapply quantum_map_lookup_lt; eassumption.
Qed.

Lemma qt_inv_post : forall qs0 q i qs s,
  qt_inv qs0 q i qs s ->
  finished s ->
  qstate_map qs0 q = Some (Env, i) ->
  exists q_out i_out dst_of (Hdim : qstate_dim qs = qstate_dim qs0),
    s Env = Some (p_end (Val (QVal q_out) :: nil)) /\
    qstate_map qs q_out = Some (Env, i_out) /\
    teleport_wire_correspondence (qstate_map qs0) (qstate_map qs) q q_out dst_of /\
    @ray_equiv (2 ^ qstate_dim qs0) 1
      (transport_state_vector Hdim (qstate_vec qs))
      (perm_vec dst_of (qstate_vec qs0)).
Proof.
  intros qs0 q i qs s [s_st [e_st [a_st [b_st [qst [HS [HE [HA [HB [Hnone [Hqamp Hst]]]]]]]]]]] Hfin Hq0.
  assert (Hi_lt : i < qstate_dim qs0) by (exact (qt_inv_q_wf_lt qs0 q i Hq0)).
  assert (Hend_S : exists lz, proc_S s_st = p_end lz).
  { destruct (Hfin Source _ HS) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_S_nonrec s_st))). }
  assert (Hend_E : exists lz, proc_E q e_st = p_end lz).
  { destruct (Hfin Env _ HE) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_E_nonrec q e_st))). }
  assert (Hend_A : exists lz, proc_A q a_st = p_end lz).
  { destruct (Hfin Alice _ HA) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_A_nonrec q a_st))). }
  assert (Hend_B : exists lz, proc_B b_st = p_end lz).
  { destruct (Hfin Bob _ HB) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_B_nonrec b_st))). }
  destruct qst;
  try solve [
    repeat match goal with
    | H : _ \/ _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    | H : exists _, _ |- _ => destruct H
    end; subst;
    unfold proc_S, proc_E, proc_A, proc_B, QT.P_S, QT.P_E, QT.P_A, QT.P_B in *;
    simpl in *; try discriminate;
    match goal with r : list u1_op |- _ => destruct r as [|[]]; simpl in *; discriminate end ].
  destruct Hst as [xs [ys [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [-> [-> [Hbe [HxsN [HqN Hspec]]]]]]]]]]]].
  destruct Hbe as [[-> [-> _]]|[-> [-> Hys_env]]];
    [destruct Hend_B as [? ?]; simpl in *; discriminate|].
  destruct Hqamp as [c [Hc [Hdim Hamp]]].
  exists ys, (qstate_dim qs0 - 1), (qt_dst i (qstate_dim qs0)), Hdim.
  repeat split.
  - exact HE.
  - exact Hys_env.
  - unfold qstate_dim in Hdim; exact Hdim.
  - intros i_in i_out Hin Hout.
    rewrite Hq0 in Hin; inversion Hin; subst i_in.
    rewrite Hys_env in Hout; inversion Hout; subst i_out.
    unfold qt_dst; rewrite Nat.eqb_refl; reflexivity.
  - intros r Hrq.
    destruct (qr_dec r xs) as [->|Hrx].
    + left; split; [exact Hxs0|intro; exact HxsN].
    + destruct (qr_dec r ys) as [->|Hry].
      * left; split; [exact Hys0|intro Hc'; contradiction].
      * pose proof (Hspec r Hrq Hrx Hry) as Hr_eq.
        destruct (qstate_map qs0 r) as [[ow idx]|] eqn:Hr0.
        -- right; exists ow, idx, (shift_wire_index i idx).
           repeat split; try exact Hr_eq.
           assert (Hidx_ne : idx <> i) by (intro Heq; subst idx; apply Hrq; exact (quantum_map_lookup_unique _ (proj2_sig (projT1 qs0)) r q ow Env i Hr0 Hq0)).
           unfold qt_dst; rewrite (proj2 (Nat.eqb_neq _ _) Hidx_ne); reflexivity.
        -- left; split; [reflexivity|intro; exact Hr_eq].
  - apply ray_equiv_of_amp with (c := c).
    + apply WF_transport_state_vector; exact (proj1 (proj2_sig (projT2 qs))).
    + apply perm_vec_wf.
    + exact Hc.
    + intro g.
      rewrite amp_transport_state_vector.
      rewrite amp_perm_vec by (intros w Hw; apply qt_dst_in_bounds; assumption).
      exact (Hamp g).
Qed.

(** ** 5. Main Invariant Preservation over [multistep] *)

Lemma qt_inv_step : forall qs0 q i actions end_state pi,
  qstate_map qs0 q = Some (Env, i) ->
  forall qs s,
    qt_inv qs0 q i qs s ->
    multistep (qs, s) actions end_state pi ->
    finished (snd end_state) ->
    exists q_out i_out dst_of (Hdim : qstate_dim (fst end_state) = qstate_dim qs0),
      snd end_state Env = Some (p_end (Val (QVal q_out) :: nil)) /\
      qstate_map (fst end_state) q_out = Some (Env, i_out) /\
      teleport_wire_correspondence (qstate_map qs0) (qstate_map (fst end_state)) q q_out dst_of /\
      @ray_equiv (2 ^ qstate_dim qs0) 1
        (transport_state_vector Hdim (qstate_vec (fst end_state)))
        (perm_vec dst_of (qstate_vec qs0)).
Proof.
  intros qs0 q i actions end_state pi Hq0.
  assert (Hi_lt : i < qstate_dim qs0) by exact (qt_inv_q_wf_lt qs0 q i Hq0).
  revert pi; induction actions as [|a la IH]; intros pi qs s Hinv Hms Hfin.
  - inversion Hms as [? ? s' Heq|]; subst.
    assert (Hinv' : qt_inv qs0 q i qs s').
    { destruct Hinv as [s_st [e_st [a_st [b_st [qst [HS [HE [HA [HB [Hnone [Hqamp Hst]]]]]]]]]]].
      exists s_st, e_st, a_st, b_st, qst.
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HS|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HE|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HA|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HB|].
      split; [intros pt H1 H2 H3 H4; rewrite (equivalent_lookup _ _ _ Heq); exact (Hnone pt H1 H2 H3 H4)|].
      split; [exact Hqamp|exact Hst]. }
    exact (qt_inv_post qs0 q i qs s' Hinv' Hfin Hq0).
  - inversion Hms as [|? [qs' s'] ? r1 r2 ? ? Hstep Htail]; subst.
    assert (Hnr := qt_inv_nonrec qs0 q i qs s Hinv).
    assert (Hpres := step_participants_present qs s a qs' s' r1 Hstep).
    destruct Hinv as [s_st [e_st [a_st [b_st [qst [HS [HE [HA [HB [Hnone [Hqamp Hst]]]]]]]]]]].
    assert (Hact : match a with
                   | Tau pt => pt = Source \/ pt = Env \/ pt = Alice \/ pt = Bob
                   | Transmit p1 p2 _ _ =>
                       (p1 = Source \/ p1 = Env \/ p1 = Alice \/ p1 = Bob) /\
                       (p2 = Source \/ p2 = Env \/ p2 = Alice \/ p2 = Bob)
                   end).
    { destruct a as [pt|p1 p2 l v]; simpl in Hpres.
      - destruct (participant_dec pt Source); auto.
        destruct (participant_dec pt Env); auto.
        destruct (participant_dec pt Alice); auto.
        destruct (participant_dec pt Bob); auto.
        exfalso; apply Hpres; exact (Hnone pt n n0 n1 n2).
      - destruct Hpres as [H1 H2]; split.
        + destruct (participant_dec p1 Source); auto.
          destruct (participant_dec p1 Env); auto.
          destruct (participant_dec p1 Alice); auto.
          destruct (participant_dec p1 Bob); auto.
          exfalso; apply H1; exact (Hnone p1 n n0 n1 n2).
        + destruct (participant_dec p2 Source); auto.
          destruct (participant_dec p2 Env); auto.
          destruct (participant_dec p2 Alice); auto.
          destruct (participant_dec p2 Bob); auto.
          exfalso; apply H2; exact (Hnone p2 n n0 n1 n2). }
    Ltac qt_bad_tau :=
      unfold QT.P_S, QT.P_E, QT.P_A, QT.P_B, QT.apply_pauli in *; simpl in *;
      match goal with
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_end _) |- _ =>
          exfalso; exact (step_end_inv _ _ _ _ _ _ _ Hp H)
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_send _ _ _ _) |- _ =>
          exfalso; exact (step_send_tau_inv _ _ _ _ _ _ _ _ _ _ Hp H)
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_recv _ _) |- _ =>
          exfalso; exact (step_recv_tau_inv _ _ _ _ _ _ _ _ Hp H)
      end.
    Ltac qt_bad_tx Hnr :=
      unfold QT.P_S, QT.P_E, QT.P_A, QT.P_B, QT.apply_pauli in *; simpl in *;
      match goal with
      | H : step (_, _) (Transmit ?p ?p _ _) _ _, H1 : ?s ?p = Some ?P1 |- _ =>
          destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P1 H H1 H1 (Hnr _ _ H1) (Hnr _ _ H1))
            as [? [? [? [? ?]]]]; discriminate
      | H : step (_, _) (Transmit ?p1 ?p2 _ _) _ _, H1 : ?s ?p1 = Some ?P1, H2 : ?s ?p2 = Some ?P2 |- _ =>
          destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P2 H H1 H2 (Hnr _ _ H1) (Hnr _ _ H2))
            as [? [? [? [? ?]]]]; discriminate
      end.
    Ltac qt_finish_none Hstep Hnone :=
      intros pt H1 H2 H3 H4;
      match type of Hstep with
      | step (_, _) (Tau _) _ _ => eapply step_other_none_tau; [exact Hstep|exact (Hnone pt H1 H2 H3 H4)]
      | step (_, _) (Transmit _ _ _ _) _ _ => eapply step_other_none_tx; [exact Hstep|exact (Hnone pt H1 H2 H3 H4)]
      end.
    Ltac qt_keep_eq Hunf Hnr :=
      rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr);
      [repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; reflexivity | | ];
      try (apply proc_S_nonrec || apply proc_E_nonrec || apply proc_A_nonrec || apply proc_B_nonrec).
    Ltac qt_unfold_tx p1 p2 Hunf Hnr :=
      rewrite (unfoldM_nonrec_eq _ _ Hunf ltac:(intros pt0 P0 Hp0;
        destruct (participant_dec pt0 p1); [subst; rewrite insert_eq in Hp0; inversion Hp0; simpl; discriminate|
        rewrite insert_neq in Hp0 by congruence;
        destruct (participant_dec pt0 p2); [subst; rewrite insert_eq in Hp0; inversion Hp0; simpl; discriminate|
        rewrite insert_neq in Hp0 by congruence; exact (Hnr _ _ Hp0)]]));
      repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption.
    destruct qst as [ | | | | | | | r1_val | r1_val r2_val | r1_val r2_val done | ].
    - (* Q_S0 *)
      destruct Hst as [-> [-> [-> [-> [Hq Hspec]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct a as [pt|p1 p2 l v].
      + destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; try qt_bad_tau.
        destruct (step_newq_amp qs s Source _ qs' s' r1 HS Hstep)
          as [xs [Hfresh [Hdim1 [Hxs1 [Hneq1 [Hamp1 [Hunf _]]]]]]].
        assert (Hxsq : xs <> q) by (intro Heq; subst xs; apply Hfresh; apply in_map_iff; exists (q, (Env, i)); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) q (Env, i))); exact Hq]).
        assert (Hxs0 : qstate_map qs0 xs = None).
        { destruct (qstate_map qs0 xs) as [v'|] eqn:Ev; [|reflexivity].
          exfalso; apply Hfresh; apply in_map_iff; exists (xs, v'); split; [reflexivity|].
          apply (proj2 (proj2 (specs _ _ _) xs v')); rewrite Hspec; [exact Ev|exact Hxsq]. }
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S1 xs), E0, A0, B0, Q_S1; repeat split.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HA.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HB.
        * qt_finish_none Hstep Hnone.
        * exists c; split; [exact Hc|split; [lia|intro g]].
          rewrite <- (amp_transport_state_vector _ _ Hdim1), (Hamp1 g), Hamp0, Hdim0.
          destruct (g (qstate_dim qs0)); lca.
        * exists xs; repeat split; try assumption.
          -- rewrite Hdim0 in Hxs1; exact Hxs1.
          -- rewrite Hneq1 by congruence; exact Hq.
          -- intros r' Hr1 Hr2; rewrite Hneq1 by exact Hr2; exact (Hspec r' Hr1).
      + destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; qt_bad_tx Hnr.
    - (* Q_S1 *)
      destruct Hst as [xs [-> [-> [-> [-> [Hxs0 [Hxsq [Hxs Hq]]]]]]]].
      destruct Hq as [Hq Hspec].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct a as [pt|p1 p2 l v].
      + destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; try qt_bad_tau.
        destruct (step_newq_amp qs s Source _ qs' s' r1 HS Hstep)
          as [ys [Hfresh [Hdim1 [Hys1 [Hneq1 [Hamp1 [Hunf _]]]]]]].
        assert (Hysq : ys <> q) by (intro Heq; subst ys; apply Hfresh; apply in_map_iff; exists (q, (Env, i)); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) q (Env, i))); exact Hq]).
        assert (Hxsys : xs <> ys) by (intro Heq; subst ys; apply Hfresh; apply in_map_iff; exists (xs, (Source, qstate_dim qs0)); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) xs _)); exact Hxs]).
        assert (Hys0 : qstate_map qs0 ys = None).
        { destruct (qstate_map qs0 ys) as [v'|] eqn:Ev; [|reflexivity].
          exfalso; apply Hfresh; apply in_map_iff; exists (ys, v'); split; [reflexivity|].
          apply (proj2 (proj2 (specs _ _ _) ys v')); rewrite Hspec; [exact Ev|exact Hysq|congruence]. }
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S2 xs ys), E0, A0, B0, Q_S2; repeat split.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HA.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HB.
        * qt_finish_none Hstep Hnone.
        * exists c; split; [exact Hc|split; [lia|intro g]].
          rewrite <- (amp_transport_state_vector _ _ Hdim1), (Hamp1 g), Hamp0, Hdim0.
          destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca.
        * exists xs, ys; repeat split; try assumption.
          -- rewrite Hneq1 by congruence; exact Hxs.
          -- rewrite Hdim0 in Hys1; exact Hys1.
          -- rewrite Hneq1 by congruence; exact Hq.
          -- intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr3; exact (Hspec r' Hr1 Hr2).
      + destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; qt_bad_tx Hnr.
    - (* Q_S2 *)
      destruct Hst as [xs [ys [-> [-> [-> [-> [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [Hxs [Hys [Hq Hspec]]]]]]]]]]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct a as [pt|p1 p2 l v].
      + destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; try qt_bad_tau.
        destruct (step_unitary_1_amp qs s Source UH xs _ qs' s' r1 Source (qstate_dim qs0) HS Hxs Hstep)
          as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S3 xs ys), E0, A0, B0, Q_S3; repeat split.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HA.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HB.
        * qt_finish_none Hstep Hnone.
        * exists (c * inv_sqrt2)%C; split; [apply Cmult_neq_0; [exact Hc|exact inv_sqrt2_neq0]|split; [lia|intro g]].
          rewrite <- (amp_transport_state_vector _ _ Hdim1), (Hamp1 g).
          rewrite amp_UH by lia.
          rewrite !Hamp0.
          assert (Heq_lt : forall k b, k < qstate_dim qs0 -> upd_bit g (qstate_dim qs0) b k = g k)
            by (intros; apply upd_bit_neq; lia).
          rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) false) g) by (intros; apply Heq_lt; exact H).
          rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) true) g) by (intros; apply Heq_lt; exact H).
          rewrite !upd_bit_eq, !upd_bit_neq by lia.
          destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca.
        * exists xs, ys; repeat split; try assumption; try (rewrite Hmap1; assumption).
      + destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; qt_bad_tx Hnr.
    - (* Q_S3 *)
      destruct Hst as [xs [ys [-> [-> [-> [-> [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [Hxs [Hys [Hq Hspec]]]]]]]]]]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct a as [pt|p1 p2 l v].
      + destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; try qt_bad_tau.
        destruct (step_unitary_2_amp qs s Source UCNOT xs ys _ qs' s' r1 Source (qstate_dim qs0) Source (S (qstate_dim qs0)) HS Hxs Hys Hstep)
          as [Hdim1 [_ [_ [_ [_ [Hmap1 [Hamp1 [Hunf _]]]]]]]].
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S4 xs ys), E0, A0, B0, Q_S4; repeat split.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HA.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HB.
        * qt_finish_none Hstep Hnone.
        * exists c; split; [exact Hc|split; [lia|intro g]].
          rewrite <- (amp_transport_state_vector _ _ Hdim1), (Hamp1 g).
          rewrite amp_UCNOT by lia.
          rewrite Hamp0.
          destruct (g (qstate_dim qs0)) eqn:E1; simpl.
          -- rewrite upd_bit_eq.
             rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (S (qstate_dim qs0)) (negb (g (S (qstate_dim qs0))))) g) by (intros; apply upd_bit_neq; lia).
             destruct (g (S (qstate_dim qs0))); simpl; lca.
          -- destruct (g (S (qstate_dim qs0))); simpl; lca.
        * exists xs, ys, Env, Source, Source; repeat split; try assumption; try (rewrite Hmap1; assumption).
          left; repeat split; reflexivity.
      + destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; qt_bad_tx Hnr.
    - (* Q_S4: Source sends xs/ys, Env sends q — all Comm_Q leave state vector unchanged! *)
      destruct Hst as [xs [ys [o_q [o_xs [o_ys [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [Hcomb [Hxs [Hys [Hq Hspec]]]]]]]]]]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct Hcomb as [[-> [-> [-> [-> [-> [-> ->]]]]]]|
                         [[-> [-> [-> [Hae ->]]]]|
                          [-> [-> [-> [Hae ->]]]]]].
      + (* S4, E0, A0, B0: only Source -> Alice (xs) possible *)
        destruct a as [pt|p1 p2 l v].
        * destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; qt_bad_tau.
        * destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try qt_bad_tx Hnr.
          destruct (step_comm_Q_val qs s Source Alice l QT.l_Source_A v xs qs' s' r1 _ _ HS HA Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite Hxs in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S5 xs ys), E0, (A1 xs), B0, Q_S4; repeat split.
          -- qt_unfold_tx Source Alice Hunf Hnr.
          -- qt_unfold_tx Source Alice Hunf Hnr.
          -- qt_unfold_tx Source Alice Hunf Hnr.
          -- qt_unfold_tx Source Alice Hunf Hnr.
          -- qt_finish_none Hstep Hnone.
          -- exists c; split; [exact Hc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists xs, ys, Env, Alice, Source; repeat split; try assumption.
             ++ right; left; repeat split; auto.
             ++ rewrite Hneq1 by congruence; exact Hys.
             ++ rewrite Hneq1 by congruence; exact Hq.
             ++ intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr2; exact (Hspec r' Hr1 Hr2 Hr3).
      + (* S5 xs ys, B0 *)
        destruct a as [pt|p1 p2 l v].
        * destruct Hae as [[-> [-> ->]]|[-> [-> ->]]];
          destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; try qt_bad_tau.
          (* Alice: CNOT q xs *)
          destruct (step_unitary_2_amp qs s Alice UCNOT q xs _ qs' s' r1 Alice i Alice (qstate_dim qs0) HA Hq Hxs Hstep)
            as [Hdim1 [_ [_ [_ [_ [Hmap1 [Hamp1 [Hunf _]]]]]]]].
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S5 xs ys), E1, (A3 xs), B0, Q_A3; repeat split.
          -- rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HS.
          -- rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
          -- rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
          -- rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HB.
          -- qt_finish_none Hstep Hnone.
          -- exists c; split; [exact Hc|split; [lia|intro g]].
             rewrite <- (amp_transport_state_vector _ _ Hdim1), (Hamp1 g).
             rewrite amp_UCNOT by lia.
             rewrite Hamp0.
             destruct (g i) eqn:Egi; simpl.
             ++ rewrite upd_bit_eq, upd_bit_neq by lia.
                rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) (negb (g (qstate_dim qs0)))) g) by (intros; apply upd_bit_neq; lia).
                destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca.
             ++ destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca.
          -- exists xs, ys, Source; repeat split; try assumption; try (rewrite Hmap1; assumption).
             ++ left; auto.
        * destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]];
            try solve [destruct Hae as [[-> [-> ->]]|[-> [-> ->]]]; simpl in HS, HE, HA, HB; qt_bad_tx Hnr].
          -- (* Source -> Bob (ys) *)
             destruct (step_comm_Q_val qs s Source Bob l QT.l_Source_B v ys qs' s' r1 _ _ HS HB Hstep)
               as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
             simpl in Hnth; inversion Hnth; subst Q.
             rewrite Hys in Hlk; inversion Hlk; subst old idx.
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists (S6 xs ys), e_st, a_st, (B1 ys), Q_S4; repeat split.
             ++ qt_unfold_tx Source Bob Hunf Hnr.
             ++ qt_unfold_tx Source Bob Hunf Hnr.
             ++ qt_unfold_tx Source Bob Hunf Hnr.
             ++ qt_unfold_tx Source Bob Hunf Hnr.
             ++ qt_finish_none Hstep Hnone.
             ++ exists c; split; [exact Hc|split; [lia|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
             ++ exists xs, ys, o_q, Alice, Bob; repeat split; try assumption.
                ** right; right; repeat split; auto.
                ** rewrite Hneq1 by congruence; exact Hxs.
                ** rewrite Hneq1 by congruence; exact Hq.
                ** intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr3; exact (Hspec r' Hr1 Hr2 Hr3).
          -- (* Env -> Alice (q) *)
             destruct Hae as [[-> [-> ->]]|[-> [-> ->]]]; try solve [simpl in HE, HA; qt_bad_tx Hnr].
             unfold QT.P_E in HE; simpl in HE, HA.
             destruct (step_comm_Q_val qs s Env Alice l QT.l_Env_A v q qs' s' r1 _ _ HE HA Hstep)
               as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
             simpl in Hnth; inversion Hnth; subst Q.
             rewrite Hq in Hlk; inversion Hlk; subst old idx.
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists (S5 xs ys), E1, (A2 xs), B0, Q_S4; repeat split.
             ++ qt_unfold_tx Env Alice Hunf Hnr.
             ++ qt_unfold_tx Env Alice Hunf Hnr.
             ++ qt_unfold_tx Env Alice Hunf Hnr.
             ++ qt_unfold_tx Env Alice Hunf Hnr.
             ++ qt_finish_none Hstep Hnone.
             ++ exists c; split; [exact Hc|split; [lia|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
             ++ exists xs, ys, Alice, Alice, Source; repeat split; try assumption.
                ** right; left; repeat split; auto.
                ** rewrite Hneq1 by congruence; exact Hxs.
                ** rewrite Hneq1 by congruence; exact Hys.
                ** intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr1; exact (Hspec r' Hr1 Hr2 Hr3).
      + (* S6 xs ys, B1 ys *)
        destruct a as [pt|p1 p2 l v].
        * destruct Hae as [[-> [-> ->]]|[-> [-> ->]]];
          destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; try qt_bad_tau.
          destruct (step_unitary_2_amp qs s Alice UCNOT q xs _ qs' s' r1 Alice i Alice (qstate_dim qs0) HA Hq Hxs Hstep)
            as [Hdim1 [_ [_ [_ [_ [Hmap1 [Hamp1 [Hunf _]]]]]]]].
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S6 xs ys), E1, (A3 xs), (B1 ys), Q_A3; repeat split.
          -- rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HS.
          -- rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
          -- rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
          -- rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HB.
          -- qt_finish_none Hstep Hnone.
          -- exists c; split; [exact Hc|split; [lia|intro g]].
             rewrite <- (amp_transport_state_vector _ _ Hdim1), (Hamp1 g).
             rewrite amp_UCNOT by lia.
             rewrite Hamp0.
             destruct (g i) eqn:Egi; simpl.
             ++ rewrite upd_bit_eq, upd_bit_neq by lia.
                rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) (negb (g (qstate_dim qs0)))) g) by (intros; apply upd_bit_neq; lia).
                destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca.
             ++ destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca.
          -- exists xs, ys, Bob; repeat split; try assumption; try (rewrite Hmap1; assumption).
             ++ right; auto.
        * destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]];
            try solve [destruct Hae as [[-> [-> ->]]|[-> [-> ->]]]; simpl in HS, HE, HA, HB; qt_bad_tx Hnr].
          destruct Hae as [[-> [-> ->]]|[-> [-> ->]]]; try solve [simpl in HE, HA; qt_bad_tx Hnr].
          unfold QT.P_E in HE; simpl in HE, HA.
          destruct (step_comm_Q_val qs s Env Alice l QT.l_Env_A v q qs' s' r1 _ _ HE HA Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite Hq in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S6 xs ys), E1, (A2 xs), (B1 ys), Q_S4; repeat split.
          -- qt_unfold_tx Env Alice Hunf Hnr.
          -- qt_unfold_tx Env Alice Hunf Hnr.
          -- qt_unfold_tx Env Alice Hunf Hnr.
          -- qt_unfold_tx Env Alice Hunf Hnr.
          -- qt_finish_none Hstep Hnone.
          -- exists c; split; [exact Hc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists xs, ys, Alice, Alice, Bob; repeat split; try assumption.
             ++ right; right; repeat split; auto.
             ++ rewrite Hneq1 by congruence; exact Hxs.
             ++ rewrite Hneq1 by congruence; exact Hys.
             ++ intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr1; exact (Hspec r' Hr1 Hr2 Hr3).
    - (* Q_A3 *)
      destruct Hst as [xs [ys [o_ys [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [-> [-> [Hsb [Hxs [Hys [Hq Hspec]]]]]]]]]]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct a as [pt|p1 p2 l v].
      + destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB;
          try (destruct Hsb as [[-> [_ ->]]|[-> [_ ->]]]; simpl in HS, HB; qt_bad_tau).
        destruct (step_unitary_1_amp qs s Alice UH q _ qs' s' r1 Alice i HA Hq Hstep)
          as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists s_st, E1, (A4 xs), b_st, Q_A4; repeat split.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HS.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HB.
        * qt_finish_none Hstep Hnone.
        * exists (c * inv_sqrt2)%C; split; [apply Cmult_neq_0; [exact Hc|exact inv_sqrt2_neq0]|split; [lia|intro g]].
          rewrite <- (amp_transport_state_vector _ _ Hdim1), (Hamp1 g).
          rewrite amp_UH by lia.
          rewrite !Hamp0; rewrite !upd_bit_eq; rewrite !upd_bit_neq by lia.
          destruct (g i) eqn:Egi, (g (qstate_dim qs0)) eqn:EgN, (g (S (qstate_dim qs0))) eqn:EgSN;
            unfold sgn_c; simpl; lca.
        * exists xs, ys, o_ys; repeat split; try assumption; try (rewrite Hmap1; assumption).
      + destruct Hsb as [[-> [-> ->]]|[-> [-> ->]]];
          destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try qt_bad_tx Hnr.
        (* Source -> Bob (ys) while Alice is at A3 *)
        destruct (step_comm_Q_val qs s Source Bob l QT.l_Source_B v ys qs' s' r1 _ _ HS HB Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        simpl in Hnth; inversion Hnth; subst Q.
        rewrite Hys in Hlk; inversion Hlk; subst old idx.
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S6 xs ys), E1, (A3 xs), (B1 ys), Q_A3; repeat split.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_finish_none Hstep Hnone.
        * exists c; split; [exact Hc|split; [lia|intro g]].
          pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
        * exists xs, ys, Bob; repeat split; try assumption.
          -- right; auto.
          -- rewrite Hneq1 by congruence; exact Hxs.
          -- rewrite Hneq1 by congruence; exact Hq.
          -- intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr3; exact (Hspec r' Hr1 Hr2 Hr3).
    - (* Q_A4: Alice measures q -> r1 *)
      destruct Hst as [xs [ys [o_ys [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [-> [-> [Hsb [Hxs [Hys [Hq Hspec]]]]]]]]]]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct a as [pt|p1 p2 l v].
      + destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB;
          try (destruct Hsb as [[-> [_ ->]]|[-> [_ ->]]]; simpl in HS, HB; qt_bad_tau).
        destruct (step_meas_amp qs s Alice q _ qs' s' r1 Alice i HA Hq Hstep)
          as [m1 [rem [Hdim_r [Hdim_r' [cm [_ [Hcm [_ [_ [Hmap' [Hamp' Hunf]]]]]]]]]]].
        assert (Hrem_eq : rem = S (qstate_dim qs0)) by lia.
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists s_st, E1, (A5 xs m1), b_st, (Q_A5 m1); repeat split.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HS.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HB.
        * qt_finish_none Hstep Hnone.
        * exists (cm * c)%C; split; [apply Cmult_neq_0; [exact Hcm|exact Hc]|split; [lia|intro g]].
          pose proof (Hamp' g) as H1; rewrite !amp_transport_state_vector in H1.
          rewrite H1, Hamp0.
          assert (Hins_N : ins_bit i m1 g (qstate_dim qs0) = g (qstate_dim qs0 - 1)) by (rewrite ins_bit_gt by lia; reflexivity).
          assert (Hins_SN : ins_bit i m1 g (S (qstate_dim qs0)) = g (qstate_dim qs0)) by (rewrite ins_bit_gt by lia; f_equal; lia).
          assert (Hins_i : ins_bit i m1 g i = m1) by apply ins_bit_eq.
          rewrite Hins_i, Hins_N, Hins_SN.
          rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0)
            (upd_bit (ins_bit i m1 g) i (xorb (g (qstate_dim qs0 - 1)) (g (qstate_dim qs0))))
            (ins_bit i (xorb (g (qstate_dim qs0 - 1)) (g (qstate_dim qs0))) g)).
          -- lca.
          -- intros k Hk.
             destruct (Nat.eq_dec k i) as [->|Hkni].
             ++ rewrite upd_bit_eq, ins_bit_eq; reflexivity.
             ++ rewrite upd_bit_neq by exact Hkni.
                destruct (Nat.lt_ge_cases k i); [rewrite !ins_bit_lt by lia|rewrite !ins_bit_gt by lia]; reflexivity.
        * exists xs, ys, o_ys; repeat split; try assumption.
          -- rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite Hxs.
             unfold shift_qubit_index, shift_wire_index; cbn [option_map fst snd].
             pose proof (quantum_map_lookup_lt qs0 q Env i Hq0).
             destruct (Nat.ltb_spec i (qstate_dim qs0)); [f_equal; f_equal | ]; try lia.
          -- rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite Hys.
             unfold shift_qubit_index, shift_wire_index; cbn [option_map fst snd].
             pose proof (quantum_map_lookup_lt qs0 q Env i Hq0).
             destruct (Nat.ltb_spec i (S (qstate_dim qs0))); [f_equal; f_equal | ]; try lia.
          -- rewrite Hmap', remove_and_reindex_lookup_eq; reflexivity.
          -- intros r' Hr1 Hr2 Hr3; rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hr1; rewrite Hspec by assumption; reflexivity.
      + destruct Hsb as [[-> [-> ->]]|[-> [-> ->]]];
          destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try qt_bad_tx Hnr.
        destruct (step_comm_Q_val qs s Source Bob l QT.l_Source_B v ys qs' s' r1 _ _ HS HB Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        simpl in Hnth; inversion Hnth; subst Q.
        rewrite Hys in Hlk; inversion Hlk; subst old idx.
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S6 xs ys), E1, (A4 xs), (B1 ys), Q_A4; repeat split.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_finish_none Hstep Hnone.
        * exists c; split; [exact Hc|split; [lia|intro g]].
          pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
        * exists xs, ys, Bob; repeat split; try assumption.
          -- right; auto.
          -- rewrite Hneq1 by congruence; exact Hxs.
          -- rewrite Hneq1 by congruence; exact Hq.
          -- intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr3; exact (Hspec r' Hr1 Hr2 Hr3).
    - (* Q_A5 r1: Alice measures xs -> r2 *)
      destruct Hst as [xs [ys [o_ys [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [-> [-> [Hsb [Hxs [Hys [Hq Hspec]]]]]]]]]]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct a as [pt|p1 p2 l v].
      + destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB;
          try (destruct Hsb as [[-> [_ ->]]|[-> [_ ->]]]; simpl in HS, HB; qt_bad_tau).
        destruct (step_meas_amp qs s Alice xs _ qs' s' r1 Alice (qstate_dim qs0 - 1) HA Hxs Hstep)
          as [m2 [rem [Hdim_r [Hdim_r' [cm [_ [Hcm [_ [_ [Hmap' [Hamp' Hunf]]]]]]]]]]].
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists s_st, E1, (A6 r1_val m2), b_st, (Q_A6 r1_val m2); repeat split.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HS.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HB.
        * qt_finish_none Hstep Hnone.
        * exists (cm * c)%C; split; [apply Cmult_neq_0; [exact Hcm|exact Hc]|split; [lia|intro g]].
          pose proof (Hamp' g) as H1; rewrite !amp_transport_state_vector in H1.
          rewrite H1, Hamp0.
          assert (Hins_Nm1 : ins_bit (qstate_dim qs0 - 1) m2 g (qstate_dim qs0 - 1) = m2) by apply ins_bit_eq.
          assert (Hins_N : ins_bit (qstate_dim qs0 - 1) m2 g (qstate_dim qs0) = g (qstate_dim qs0 - 1))
            by (rewrite ins_bit_gt by lia; reflexivity).
          rewrite Hins_Nm1, Hins_N.
          rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0)
            (ins_bit i (xorb m2 (g (qstate_dim qs0 - 1))) (ins_bit (qstate_dim qs0 - 1) m2 g))
            (fun w => if w =? i then xorb m2 (g (qstate_dim qs0 - 1)) else g (shift_wire_index i w))).
          -- lca.
          -- intros k Hk.
             destruct (Nat.lt_ge_cases k i) as [Hlt|Hge].
             ++ rewrite ins_bit_lt by exact Hlt.
                rewrite (proj2 (Nat.eqb_neq k i) ltac:(lia)), shift_wire_index_lt by exact Hlt.
                apply ins_bit_lt; lia.
             ++ destruct (Nat.eq_dec k i) as [->|Hgt].
                ** rewrite ins_bit_eq, Nat.eqb_refl; reflexivity.
                ** rewrite ins_bit_gt by lia.
                   rewrite (proj2 (Nat.eqb_neq k i) Hgt), shift_wire_index_gt by lia.
                   rewrite ins_bit_lt by lia; f_equal; lia.
        * exists xs, ys, o_ys; repeat split; try assumption.
          -- destruct Hsb as [[-> [-> ->]]|[-> [-> ->]]]; [left; auto | right; split; [reflexivity | split; [reflexivity | left; auto]]].
          -- rewrite Hmap', remove_and_reindex_lookup_eq; reflexivity.
          -- rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite Hys.
             unfold shift_qubit_index, shift_wire_index; cbn [option_map fst snd].
             pose proof (quantum_map_lookup_lt qs0 q Env i Hq0).
             destruct (Nat.ltb_spec (qstate_dim qs0 - 1) (qstate_dim qs0)); [f_equal; f_equal | ]; try lia.
          -- rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite Hq; reflexivity.
          -- intros r' Hr1 Hr2 Hr3.
             rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hr2; rewrite Hspec by assumption.
             destruct (qstate_map qs0 r') as [[ow idx]|] eqn:Er0; cbn [option_map]; [|reflexivity].
             unfold shift_qubit_index, shift_wire_index; cbn [fst snd].
             assert (Hidx_lt : idx < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 r' ow idx Er0).
             assert (Hidx_ne : idx <> i) by (intro Heq; subst idx; apply Hr1; exact (quantum_map_lookup_unique _ (proj2_sig (projT1 qs0)) r' q ow Env i Er0 Hq0)).
             pose proof (quantum_map_lookup_lt qs0 q Env i Hq0).
             destruct (Nat.ltb_spec i idx); destruct (Nat.ltb_spec (qstate_dim qs0 - 1) (Nat.pred idx));
               destruct (Nat.ltb_spec (qstate_dim qs0 - 1) idx); try lia; reflexivity.
      + destruct Hsb as [[-> [-> ->]]|[-> [-> ->]]];
          destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try qt_bad_tx Hnr.
        destruct (step_comm_Q_val qs s Source Bob l QT.l_Source_B v ys qs' s' r1 _ _ HS HB Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        simpl in Hnth; inversion Hnth; subst Q.
        rewrite Hys in Hlk; inversion Hlk; subst old idx.
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S6 xs ys), E1, (A5 xs r1_val), (B1 ys), (Q_A5 r1_val); repeat split.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_unfold_tx Source Bob Hunf Hnr.
        * qt_finish_none Hstep Hnone.
        * exists c; split; [exact Hc|split; [lia|intro g]].
          pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
        * exists xs, ys, Bob; repeat split; try assumption.
          -- right; auto.
          -- rewrite Hneq1 by congruence; exact Hxs.
          -- rewrite Hneq1 by congruence; exact Hq.
          -- intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr3; exact (Hspec r' Hr1 Hr2 Hr3).
    - (* Q_A6 r1 r2 *)
      destruct Hst as [xs [ys [o_ys [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [-> [Hcomb [Hxs [Hys [Hq Hspec]]]]]]]]]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct Hcomb as [[-> [-> [-> ->]]]|[-> [-> Hcomb']]].
      + (* S5, Source -> Bob only *)
        destruct a as [pt|p1 p2 l v].
        * destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; qt_bad_tau.
        * destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try qt_bad_tx Hnr.
          destruct (step_comm_Q_val qs s Source Bob l QT.l_Source_B v ys qs' s' r1 _ _ HS HB Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite Hys in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S6 xs ys), E1, (A6 r1_val r2_val), (B1 ys), (Q_A6 r1_val r2_val); repeat split.
          -- qt_unfold_tx Source Bob Hunf Hnr.
          -- qt_unfold_tx Source Bob Hunf Hnr.
          -- qt_unfold_tx Source Bob Hunf Hnr.
          -- qt_unfold_tx Source Bob Hunf Hnr.
          -- qt_finish_none Hstep Hnone.
          -- exists c; split; [exact Hc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists xs, ys, Bob; repeat split; try assumption.
             ++ right; split; [reflexivity|split; [reflexivity|left; auto]].
             ++ rewrite Hneq1 by congruence; exact Hxs.
             ++ rewrite Hneq1 by congruence; exact Hq.
             ++ intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr3; exact (Hspec r' Hr1 Hr2 Hr3).
      + destruct Hcomb' as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]].
        * (* A6 -> Bob (r1) *)
          destruct a as [pt|p1 p2 l v]; [destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; qt_bad_tau|].
          destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try qt_bad_tx Hnr.
          destruct (step_comm_C_val qs s Alice Bob l QT.l_r1 v (Primitives.Bool r1_val) qs' s' r1 _ _
            ltac:(intros ? Heq; discriminate) HA HB Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q; subst qs'.
          eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists (S6 xs ys), E1, (A7 r2_val), (B2 ys r1_val), (Q_A6 r1_val r2_val); repeat split.
          -- qt_unfold_tx Alice Bob Hunf Hnr.
          -- qt_unfold_tx Alice Bob Hunf Hnr.
          -- qt_unfold_tx Alice Bob Hunf Hnr.
          -- qt_unfold_tx Alice Bob Hunf Hnr.
          -- qt_finish_none Hstep Hnone.
          -- exists c; split; [exact Hc|split; [exact Hdim0|exact Hamp0]].
          -- exists xs, ys, Bob; repeat split; try assumption.
             right; split; [reflexivity|split; [reflexivity|right; left; auto]].
        * (* A7 -> Bob (r2) *)
          destruct a as [pt|p1 p2 l v]; [destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; qt_bad_tau|].
          destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try qt_bad_tx Hnr.
          destruct (step_comm_C_val qs s Alice Bob l QT.l_r2 v (Primitives.Bool r2_val) qs' s' r1 _ _
            ltac:(intros ? Heq; discriminate) HA HB Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q; subst qs'.
          eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists (S6 xs ys), E1, A8, (B3 ys r1_val r2_val), (Q_A6 r1_val r2_val); repeat split.
          -- qt_unfold_tx Alice Bob Hunf Hnr.
          -- qt_unfold_tx Alice Bob Hunf Hnr.
          -- qt_unfold_tx Alice Bob Hunf Hnr.
          -- qt_unfold_tx Alice Bob Hunf Hnr.
          -- qt_finish_none Hstep Hnone.
          -- exists c; split; [exact Hc|split; [exact Hdim0|exact Hamp0]].
          -- exists xs, ys, Bob; repeat split; try assumption.
             right; split; [reflexivity|split; [reflexivity|right; right; left; auto]].
        * (* B3: outer IF on r1 *)
          destruct a as [pt|p1 p2 l v]; [|destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; qt_bad_tx Hnr].
          destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; try qt_bad_tau.
          destruct (step_inv_If qs s Bob _ _ _ qs' s' r1 HB Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
            simpl in Hev; inversion Hev; subst r1_val qs'.
          -- eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists (S6 xs ys), E1, A8, (B3a ys false r2_val), (Q_A6 false r2_val); repeat split.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HS.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HA.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
             ++ qt_finish_none Hstep Hnone.
             ++ exists c; split; [exact Hc|split; [exact Hdim0|exact Hamp0]].
             ++ exists xs, ys, Bob; repeat split; try assumption.
                right; split; [reflexivity|split; [reflexivity|right; right; right; auto]].
          -- eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists (S6 xs ys), E1, A8, (B3a ys true r2_val), (Q_A6 true r2_val); repeat split.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HS.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HE.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_neq by discriminate; exact HA.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(simpl; discriminate)), insert_eq; reflexivity.
             ++ qt_finish_none Hstep Hnone.
             ++ exists c; split; [exact Hc|split; [exact Hdim0|exact Hamp0]].
             ++ exists xs, ys, Bob; repeat split; try assumption.
                right; split; [reflexivity|split; [reflexivity|right; right; right; auto]].
        * (* B3a: inner IF on r2 -> B_u1 *)
          destruct a as [pt|p1 p2 l v]; [|destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; qt_bad_tx Hnr].
          destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; try qt_bad_tau.
          destruct (step_inv_If qs s Bob _ _ _ qs' s' r1 HB Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
            simpl in Hev; inversion Hev; subst r2_val qs'.
          -- eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists (S6 xs ys), E1, A8, (B_u1 ys r1_val false nil (qt_pauli_ops r1_val false)), (Q_Bu1 r1_val false nil); repeat split.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct r1_val; simpl; discriminate)), insert_neq by discriminate; exact HS.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct r1_val; simpl; discriminate)), insert_neq by discriminate; exact HE.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct r1_val; simpl; discriminate)), insert_neq by discriminate; exact HA.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct r1_val; simpl; discriminate)), insert_eq; destruct r1_val; reflexivity.
             ++ qt_finish_none Hstep Hnone.
             ++ exists c; split; [exact Hc|split; [exact Hdim0|intro g; rewrite Hamp0; simpl; lca]].
             ++ exists xs, ys, (qt_pauli_ops r1_val false); repeat split; try assumption.
          -- eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists (S6 xs ys), E1, A8, (B_u1 ys r1_val true nil (qt_pauli_ops r1_val true)), (Q_Bu1 r1_val true nil); repeat split.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct r1_val; simpl; discriminate)), insert_neq by discriminate; exact HS.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct r1_val; simpl; discriminate)), insert_neq by discriminate; exact HE.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct r1_val; simpl; discriminate)), insert_neq by discriminate; exact HA.
             ++ rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct r1_val; simpl; discriminate)), insert_eq; destruct r1_val; reflexivity.
             ++ qt_finish_none Hstep Hnone.
             ++ exists c; split; [exact Hc|split; [exact Hdim0|intro g; rewrite Hamp0; simpl; lca]].
             ++ exists xs, ys, (qt_pauli_ops r1_val true); repeat split; try assumption.
    - (* Q_Bu1 r1 r2 done *)
      destruct Hst as [xs [ys [rem [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [-> [-> [-> [-> [Hops [Hxs [Hys [Hq Hspec]]]]]]]]]]]]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct rem as [|op rem'].
      + (* Finished all Pauli micro-gates! *)
        simpl in HB.
        destruct a as [pt|p1 p2 l v]; [destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; qt_bad_tau|].
        destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try qt_bad_tx Hnr.
        destruct (step_comm_Q_val qs s Bob Env l QT.l_Env_B v ys qs' s' r1 _ _ HB HE Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        simpl in Hnth; inversion Hnth; subst Q.
        rewrite Hys in Hlk; inversion Hlk; subst old idx.
        rewrite app_nil_r in Hops; subst done.
        destruct (qt_pauli_ops_spec r1_val r2_val) as [cp [Hcp Hpspec]].
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S6 xs ys), (E2 ys), A8, B5, Q_Done; repeat split.
        * qt_unfold_tx Bob Env Hunf Hnr.
        * qt_unfold_tx Bob Env Hunf Hnr.
        * qt_unfold_tx Bob Env Hunf Hnr.
        * qt_unfold_tx Bob Env Hunf Hnr.
        * qt_finish_none Hstep Hnone.
        * exists (c * cp)%C; split; [apply Cmult_neq_0; [exact Hc|exact Hcp]|split; [lia|intro g]].
          pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hamp0.
          unfold qt_pauli_ops in Hpspec |- *.
          rewrite (Hpspec (fun y => amp (qstate_dim qs0) (qstate_vec qs0)
            (fun w => if w =? i then y else g (shift_wire_index i w))) (g (qstate_dim qs0 - 1)%nat)).
          rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0)
            (fun w => if w =? i then g (qstate_dim qs0 - 1)%nat else g (shift_wire_index i w))
            (fun w => g (qt_dst i (qstate_dim qs0) w))) by (intros k _; unfold qt_dst; destruct (k =? i); reflexivity).
          lca.
        * exists xs, ys; repeat split; try assumption.
          -- right; auto.
          -- rewrite Hneq1 by congruence; exact Hxs.
          -- rewrite Hneq1 by congruence; exact Hq.
          -- intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr3; exact (Hspec r' Hr1 Hr2 Hr3).
      + (* Step one micro-gate op in rem = op :: rem' *)
        destruct a as [pt|p1 p2 l v]; [|destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try (destruct op; simpl in HB); qt_bad_tx Hnr].
        destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; try (destruct op; simpl in HB; qt_bad_tau).
        assert (Hstep_u : exists (Hdim1 : qstate_dim qs' = qstate_dim qs),
          qstate_map qs' = qstate_map qs /\
          (forall g, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g =
             amp (qstate_dim qs)
               (uc_eval (match op with
                         | OpH => @SQIR.H (qstate_dim qs) (qstate_dim qs0 - 1)
                         | OpS => @SQIR.P (qstate_dim qs) (qstate_dim qs0 - 1)
                         | OpT => @SQIR.T (qstate_dim qs) (qstate_dim qs0 - 1)
                         end) × qstate_vec qs) g) /\
          unfoldM (insert s Bob (run_u1 rem' ys (Env .+ QT.l_Env_B <. (Val (QVal ys)) .>; (p_end nil)))) s').
        { destruct op; simpl in HB;
          destruct (step_unitary_1_amp qs s Bob _ ys _ qs' s' r1 Bob (qstate_dim qs0 - 1) HB Hys Hstep)
            as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]];
          exists Hdim1; repeat split; assumption. }
        destruct Hstep_u as [Hdim1 [Hmap1 [Hamp1 Hunf]]].
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S6 xs ys), E1, A8, (B_u1 ys r1_val r2_val (done ++ op :: nil) rem'), (Q_Bu1 r1_val r2_val (done ++ op :: nil)); repeat split.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct rem' as [|[]]; simpl; discriminate)), insert_neq by discriminate; exact HS.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct rem' as [|[]]; simpl; discriminate)), insert_neq by discriminate; exact HE.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct rem' as [|[]]; simpl; discriminate)), insert_neq by discriminate; exact HA.
        * rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr ltac:(destruct rem' as [|[]]; simpl; discriminate)), insert_eq; reflexivity.
        * qt_finish_none Hstep Hnone.
        * exists c; split; [exact Hc|split; [lia|intro g]].
          pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1.
          rewrite H1.
          set (F := fun x : bool => (sgn_c (r1_val && xorb r2_val x) *
            amp (qstate_dim qs0) (qstate_vec qs0) (fun w => if w =? i then xorb r2_val x else g (shift_wire_index i w)))%C).
          assert (Hinv_rest : forall b0 w, w < qstate_dim qs0 -> w <> i ->
            upd_bit g (qstate_dim qs0 - 1) b0 (shift_wire_index i w) = g (shift_wire_index i w)).
          { intros; apply upd_bit_neq.
            unfold shift_wire_index; destruct (i <? w) eqn:Ecmp; [apply Nat.ltb_lt in Ecmp|apply Nat.ltb_ge in Ecmp]; lia. }
          assert (HF_upd : forall b0,
            eval_u1_fn done (fun x => (sgn_c (r1_val && xorb r2_val x) *
              amp (qstate_dim qs0) (qstate_vec qs0) (fun w => if w =? i then xorb r2_val x else upd_bit g (qstate_dim qs0 - 1) b0 (shift_wire_index i w)))%C) b0 =
            eval_u1_fn done F b0).
          { intro b0; apply eval_u1_fn_ext; intro x; unfold F; f_equal.
            apply amp_ext; intros w Hw; destruct (w =? i) eqn:Ew; [reflexivity|].
            apply Nat.eqb_neq in Ew; exact (Hinv_rest b0 w Hw Ew). }
          rewrite eval_u1_fn_app.
          destruct op; simpl.
          -- rewrite amp_UH by lia.
             rewrite !Hamp0; rewrite !upd_bit_eq; rewrite !HF_upd; lca.
          -- rewrite amp_US by lia.
             rewrite Hamp0; unfold F; destruct (g (qstate_dim qs0 - 1)%nat); lca.
          -- rewrite amp_UT by lia.
             rewrite Hamp0; unfold F; destruct (g (qstate_dim qs0 - 1)%nat); lca.
        * exists xs, ys, rem'; repeat split; try assumption; try (rewrite Hmap1; assumption).
          -- rewrite <- app_assoc; exact Hops.
    - (* Q_Done *)
      destruct Hst as [xs [ys [Hxs0 [Hys0 [Hxsq [Hysq [Hxsys [-> [-> [Hbe [Hxs Hq]]]]]]]]]]].
      destruct Hqamp as [c [Hc [Hdim0 Hamp0]]].
      destruct Hbe as [[-> [-> Hys]]|[-> [-> Hys]]].
      + destruct a as [pt|p1 p2 l v]; [destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; qt_bad_tau|].
        destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; try qt_bad_tx Hnr.
        destruct (step_comm_Q_val qs s Bob Env l QT.l_Env_B v ys qs' s' r1 _ _ HB HE Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hvr1 [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        simpl in Hnth; inversion Hnth; subst Q.
        rewrite Hys in Hlk; inversion Hlk; subst old idx.
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists (S6 xs ys), (E2 ys), A8, B5, Q_Done; repeat split.
        * qt_unfold_tx Bob Env Hunf Hnr.
        * qt_unfold_tx Bob Env Hunf Hnr.
        * qt_unfold_tx Bob Env Hunf Hnr.
        * qt_unfold_tx Bob Env Hunf Hnr.
        * qt_finish_none Hstep Hnone.
        * exists c; split; [exact Hc|split; [lia|intro g]].
          pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
        * exists xs, ys; repeat split; try assumption.
          -- right; auto.
          -- rewrite Hneq1 by congruence; exact Hxs.
          -- rewrite Hneq1 by congruence; exact (proj1 Hq).
          -- intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr3; exact (proj2 Hq r' Hr1 Hr2 Hr3).
      + destruct a as [pt|p1 p2 l v]; [destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB; qt_bad_tau|].
        destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB; qt_bad_tx Hnr.
Qed.

(** ** 6. Main Theorem *)

Theorem QuantumTeleportation_correct : QuantumTeleportation_correct_spec.
Proof.
  intros starting_qstate end_state q i actions pi Hms Hfin Hq0.
  eapply qt_inv_step; [exact Hq0| |exact Hms|exact Hfin].
  exists S0, E0, A0, B0, Q_S0.
  split; [unfold QT.quantum_teleportation; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [unfold QT.quantum_teleportation; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [unfold QT.quantum_teleportation; rewrite insert_eq; reflexivity|].
  split; [unfold QT.quantum_teleportation; rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split.
  - intros pt H1 H2 H3 H4.
    unfold QT.quantum_teleportation.
    repeat rewrite insert_neq by congruence; reflexivity.
  - split.
    + exists Complex.C1; split; [exact C1_neq_C0|split; [reflexivity|intro g; lca]].
    + split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [exact Hq0|intros; reflexivity]]]]].
Qed.
