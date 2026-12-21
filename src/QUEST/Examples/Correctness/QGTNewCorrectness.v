(** * Functional Correctness of Quantum Gate Teleportation (Arbitrary Input States)
    ===============================================================================

    Proves [CorrectnessSpecs.QuantumGateTeleportation_correct_spec] with zero
    [Admitted] proofs and zero new axioms, for any well-formed input quantum
    state of any dimension [N >= 2] and any distinct input qubit references
    [qA <> qB] owned by [Env] at arbitrary distinct wire indices [iA, iB < N]
    (possibly arbitrarily entangled with [N - 2] spectators).
*)

From SQIR Require Import SQIR UnitaryOps.
Require Import Reals Nat Bool List Lia.
Require Import Automation FMap header Primitives Process ExamplesHelpers.
Require Import FunctionalCorrectnessHelpers StateSpecHelpers CorrectnessSpecs.
Require Import BasisSemantics StepSemantics.
Require QuantumGateTeleportation.

Local Open Scope nat_scope.

Module QGT := QuantumGateTeleportation.

(** ** 1. Single-Qubit Helpers and Terminal Algebraic Cancellation *)

Definition sgn_c (b : bool) : Complex.C :=
  if b then (-Complex.C1)%C else Complex.C1.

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

Definition A_pre_ops : list u1_op := OpH :: OpH :: OpS :: OpS :: OpH :: nil.
Definition B_pre_ops : list u1_op := OpS :: OpS :: OpS :: OpH :: nil.
Definition S_ops : list u1_op := OpS :: nil.
Definition Sdag_ops : list u1_op := OpS :: OpS :: OpS :: nil.
Definition X_ops : list u1_op := OpH :: OpS :: OpS :: OpH :: nil.

Definition A_meas_val (bA b_qa xa : bool) : Complex.C :=
  (sgn_c (bA && b_qa) * sgn_c (negb xa && b_qa))%C.

Definition B_meas_val (bB b_qb xb : bool) : Complex.C :=
  (sgn_c (bB && b_qb) * (if b_qb then (-Ci)%C else Complex.C1) * sgn_c (xb && b_qb))%C.

Definition A_final_val (xa xb bA b_qa : bool) : Complex.C :=
  ((if Bool.eqb xa xb then (if bA then (-Ci)%C else Complex.C1) else (if bA then Ci else Complex.C1)) *
   A_meas_val bA b_qa xa)%C.

Definition B_final_val (xa xb bB b_qb : bool) : Complex.C :=
  ((if Bool.eqb xa xb then (if bB then Ci else Complex.C1) else (if bB then (-Ci)%C else Complex.C1)) *
   B_meas_val bB b_qb xb)%C.

Lemma eval_A_pre_ops : forall bA b_qa xa,
  eval_u1_fn A_pre_ops (fun x => (sgn_c (bA && b_qa) * (if Bool.eqb x b_qa then Complex.C1 else Complex.C0))%C) xa =
    (inv_sqrt2 * A_meas_val bA b_qa xa)%C.
Proof.
  intros bA b_qa xa.
  change A_pre_ops with ((OpH :: nil) ++ (OpH :: OpS :: OpS :: OpH :: nil)).
  rewrite eval_u1_fn_app, eval_u1_X.
  destruct bA, b_qa, xa; unfold A_meas_val, sgn_c; simpl; lca.
Qed.

Lemma eval_B_pre_ops : forall bB b_qb xb,
  eval_u1_fn B_pre_ops (fun x => (sgn_c (bB && b_qb) * (if Bool.eqb x b_qb then Complex.C1 else Complex.C0))%C) xb =
    (inv_sqrt2 * B_meas_val bB b_qb xb)%C.
Proof.
  intros bB b_qb xb.
  change B_pre_ops with ((OpS :: OpS :: OpS :: nil) ++ (OpH :: nil)).
  rewrite eval_u1_fn_app.
  rewrite (eval_u1_fn_ext (OpH :: nil) _ (fun x => ((if x then -Ci else Complex.C1) * (sgn_c (bB && b_qb) * (if Bool.eqb x b_qb then Complex.C1 else Complex.C0)))%C) xb (eval_u1_Sdag _)).
  destruct bB, b_qb, xb; unfold B_meas_val, sgn_c; simpl; lca.
Qed.

Lemma qgt_terminal_cancel : forall xa xb : bool,
  exists c : Complex.C, c <> Complex.C0 /\
    forall bA bB : bool,
      (A_final_val xa xb bA false * B_final_val xa xb bB true +
       A_final_val xa xb bA true * B_final_val xa xb bB false)%C =
      (c * (if andb bA bB then (-Complex.C1)%C else Complex.C1))%C.
Proof.
  intros xa xb.
  exists (sgn_c xa * (if Bool.eqb xa xb then (-Complex.C1 - Ci)%C else (-Complex.C1 + Ci)%C))%C.
  split.
  - apply Cmult_neq_0.
    + destruct xa; unfold sgn_c; [intro H; inversion H; lra|exact C1_neq_C0].
    + destruct (Bool.eqb xa xb); intro H; inversion H; lra.
  - intros bA bB; destruct xa, xb, bA, bB; unfold A_final_val, B_final_val, A_meas_val, B_meas_val, sgn_c; simpl; lca.
Qed.

(** ** 2. Participant Stage Automata *)

Inductive S_stage :=
| S0
| S1 (qa : qubit_reference)
| S2 (qa qb : qubit_reference)
| S3 (qa qb : qubit_reference)
| S4 (qa qb : qubit_reference)
| S_X (qa qb : qubit_reference) (done rem : list u1_op)
| S5 (qa qb : qubit_reference)
| S6 (qa qb : qubit_reference)
| S7.

Inductive E_stage :=
| E0
| E1
| E2
| E3
| E4.

Inductive A_stage :=
| A0
| A1
| A2 (qa : qubit_reference)
| A3 (qa : qubit_reference)
| A4 (qa : qubit_reference)
| A_u1 (qa : qubit_reference) (done rem : list u1_op)
| A5 (qa : qubit_reference)
| A6 (xa : bool)
| A7 (xa : bool)
| A8 (xa xb : bool)
| A9 (xa xb : bool) (done rem : list u1_op)
| A10
| A11.

Inductive B_stage :=
| B0
| B1
| B2 (qb : qubit_reference)
| B3 (qb : qubit_reference)
| B4 (qb : qubit_reference)
| B_u1 (qb : qubit_reference) (done rem : list u1_op)
| B5 (qb : qubit_reference)
| B6 (xb : bool)
| B7 (xa xb : bool)
| B8 (xa xb : bool)
| B9 (xa xb : bool) (done rem : list u1_op)
| B10
| B11.

Definition proc_S (st : S_stage) : process :=
  match st with
  | S0 => QGT.P_S
  | S1 qa => subst_env_proc (QVal qa :: nil) 0
      (p_newq (H (Var 1) (CNOT (Var 1) (Var 0) (X (Var 0)
        (Alice .+ QGT.l_a_in <. Var 1 .>; (Bob .+ QGT.l_b_in <. Var 0 .>; (p_end nil)))))))
  | S2 qa qb => H (Val (QVal qa)) (CNOT (Val (QVal qa)) (Val (QVal qb)) (X (Val (QVal qb))
      (Alice .+ QGT.l_a_in <. Val (QVal qa) .>; (Bob .+ QGT.l_b_in <. Val (QVal qb) .>; (p_end nil)))))
  | S3 qa qb => CNOT (Val (QVal qa)) (Val (QVal qb)) (X (Val (QVal qb))
      (Alice .+ QGT.l_a_in <. Val (QVal qa) .>; (Bob .+ QGT.l_b_in <. Val (QVal qb) .>; (p_end nil))))
  | S4 qa qb => X (Val (QVal qb))
      (Alice .+ QGT.l_a_in <. Val (QVal qa) .>; (Bob .+ QGT.l_b_in <. Val (QVal qb) .>; (p_end nil)))
  | S_X qa qb _ rem => run_u1 rem qb
      (Alice .+ QGT.l_a_in <. Val (QVal qa) .>; (Bob .+ QGT.l_b_in <. Val (QVal qb) .>; (p_end nil)))
  | S5 qa qb => Alice .+ QGT.l_a_in <. Val (QVal qa) .>; (Bob .+ QGT.l_b_in <. Val (QVal qb) .>; (p_end nil))
  | S6 _ qb => Bob .+ QGT.l_b_in <. Val (QVal qb) .>; (p_end nil)
  | S7 => p_end nil
  end.

Definition proc_E (qA qB : qubit_reference) (st : E_stage) : process :=
  match st with
  | E0 => QGT.P_E qA qB
  | E1 => Bob .+ QGT.l_B_in <. Val (QVal qB) .>; (Alice .& QGT.l_A_out .; (Bob .& QGT.l_B_out .; (p_end (Var 1 :: Var 0 :: nil))))
  | E2 => Alice .& QGT.l_A_out .; (Bob .& QGT.l_B_out .; (p_end (Var 1 :: Var 0 :: nil)))
  | E3 => Bob .& QGT.l_B_out .; (p_end (Val (QVal qA) :: Var 0 :: nil))
  | E4 => p_end (Val (QVal qA) :: Val (QVal qB) :: nil)
  end.

Definition proc_A (qA : qubit_reference) (st : A_stage) : process :=
  match st with
  | A0 => QGT.P_A
  | A1 => Source .& QGT.l_a_in .; (CZ (Val (QVal qA)) (Var 0) (H (Var 0) (X (Var 0)
      (p_measure (Var 0) (Bob .+ QGT.l_xa <. Var 0 .>; (Bob .& QGT.l_xb .;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN Sdag (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
         ELSE (S_ (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))))))))))
  | A2 qa => CZ (Val (QVal qA)) (Val (QVal qa)) (H (Val (QVal qa)) (X (Val (QVal qa))
      (p_measure (Val (QVal qa)) (Bob .+ QGT.l_xa <. Var 0 .>; (Bob .& QGT.l_xb .;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN Sdag (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
         ELSE (S_ (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil)))))))))
  | A3 qa => CNOT (Val (QVal qA)) (Val (QVal qa)) (H (Val (QVal qa)) (H (Val (QVal qa)) (X (Val (QVal qa))
      (p_measure (Val (QVal qa)) (Bob .+ QGT.l_xa <. Var 0 .>; (Bob .& QGT.l_xb .;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN Sdag (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
         ELSE (S_ (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))))))))))
  | A4 qa => H (Val (QVal qa)) (H (Val (QVal qa)) (X (Val (QVal qa))
      (p_measure (Val (QVal qa)) (Bob .+ QGT.l_xa <. Var 0 .>; (Bob .& QGT.l_xb .;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN Sdag (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
         ELSE (S_ (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil)))))))))
  | A_u1 qa _ rem => run_u1 rem qa
      (p_measure (Val (QVal qa)) (Bob .+ QGT.l_xa <. Var 0 .>; (Bob .& QGT.l_xb .;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN Sdag (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
         ELSE (S_ (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil)))))))
  | A5 qa => p_measure (Val (QVal qa)) (Bob .+ QGT.l_xa <. Var 0 .>; (Bob .& QGT.l_xb .;
      (IF (Op Beq (Var 0 :: Var 1 :: nil))
       THEN Sdag (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
       ELSE (S_ (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))))))
  | A6 xa => Bob .+ QGT.l_xa <. Val (Primitives.Bool xa) .>; (Bob .& QGT.l_xb .;
      (IF (Op Beq (Var 0 :: Val (Primitives.Bool xa) :: nil))
       THEN Sdag (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
       ELSE (S_ (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil)))))
  | A7 xa => Bob .& QGT.l_xb .;
      (IF (Op Beq (Var 0 :: Val (Primitives.Bool xa) :: nil))
       THEN Sdag (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
       ELSE (S_ (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))))
  | A8 xa xb => IF (Op Beq (Val (Primitives.Bool xb) :: Val (Primitives.Bool xa) :: nil))
      THEN Sdag (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
      ELSE (S_ (Val (QVal qA)) (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil)))
  | A9 _ _ _ rem => run_u1 rem qA (Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil))
  | A10 => Env .+ QGT.l_A_out <. Val (QVal qA) .>; (p_end nil)
  | A11 => p_end nil
  end.

Definition proc_B (qB : qubit_reference) (st : B_stage) : process :=
  match st with
  | B0 => QGT.P_B
  | B1 => Source .& QGT.l_b_in .; (CZ (Val (QVal qB)) (Var 0) (Sdag (Var 0) (H (Var 0)
      (p_measure (Var 0) (Alice .& QGT.l_xa .; (Alice .+ QGT.l_xb <. Var 1 .>;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN S_ (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
         ELSE (Sdag (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))))))))))
  | B2 qb => CZ (Val (QVal qB)) (Val (QVal qb)) (Sdag (Val (QVal qb)) (H (Val (QVal qb))
      (p_measure (Val (QVal qb)) (Alice .& QGT.l_xa .; (Alice .+ QGT.l_xb <. Var 1 .>;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN S_ (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
         ELSE (Sdag (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil)))))))))
  | B3 qb => CNOT (Val (QVal qB)) (Val (QVal qb)) (H (Val (QVal qb)) (Sdag (Val (QVal qb)) (H (Val (QVal qb))
      (p_measure (Val (QVal qb)) (Alice .& QGT.l_xa .; (Alice .+ QGT.l_xb <. Var 1 .>;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN S_ (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
         ELSE (Sdag (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))))))))))
  | B4 qb => H (Val (QVal qb)) (Sdag (Val (QVal qb)) (H (Val (QVal qb))
      (p_measure (Val (QVal qb)) (Alice .& QGT.l_xa .; (Alice .+ QGT.l_xb <. Var 1 .>;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN S_ (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
         ELSE (Sdag (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil)))))))))
  | B_u1 qb _ rem => run_u1 rem qb
      (p_measure (Val (QVal qb)) (Alice .& QGT.l_xa .; (Alice .+ QGT.l_xb <. Var 1 .>;
        (IF (Op Beq (Var 0 :: Var 1 :: nil))
         THEN S_ (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
         ELSE (Sdag (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil)))))))
  | B5 qb => p_measure (Val (QVal qb)) (Alice .& QGT.l_xa .; (Alice .+ QGT.l_xb <. Var 1 .>;
      (IF (Op Beq (Var 0 :: Var 1 :: nil))
       THEN S_ (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
       ELSE (Sdag (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))))))
  | B6 xb => Alice .& QGT.l_xa .; (Alice .+ QGT.l_xb <. Val (Primitives.Bool xb) .>;
      (IF (Op Beq (Var 0 :: Val (Primitives.Bool xb) :: nil))
       THEN S_ (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
       ELSE (Sdag (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil)))))
  | B7 xa xb => Alice .+ QGT.l_xb <. Val (Primitives.Bool xb) .>;
      (IF (Op Beq (Val (Primitives.Bool xa) :: Val (Primitives.Bool xb) :: nil))
       THEN S_ (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
       ELSE (Sdag (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))))
  | B8 xa xb => IF (Op Beq (Val (Primitives.Bool xa) :: Val (Primitives.Bool xb) :: nil))
      THEN S_ (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
      ELSE (Sdag (Val (QVal qB)) (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil)))
  | B9 _ _ _ rem => run_u1 rem qB (Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil))
  | B10 => Env .+ QGT.l_B_out <. Val (QVal qB) .>; (p_end nil)
  | B11 => p_end nil
  end.

Lemma proc_S_nonrec : forall st R, proc_S st <> p_rec R.
Proof. intros []; simpl; try discriminate; destruct rem as [|[]]; simpl; discriminate. Qed.
Lemma proc_E_nonrec : forall qA qB st R, proc_E qA qB st <> p_rec R.
Proof. intros qA qB []; simpl; discriminate. Qed.
Lemma proc_A_nonrec : forall qA st R, proc_A qA st <> p_rec R.
Proof. intros qA []; simpl; try discriminate; destruct rem as [|[]]; simpl; discriminate. Qed.
Lemma proc_B_nonrec : forall qB st R, proc_B qB st <> p_rec R.
Proof. intros qB []; simpl; try discriminate; destruct rem as [|[]]; simpl; discriminate. Qed.

(** ** 3. Factored Entangled-Bell-Ancilla Quantum Invariant *)

Inductive AQ_q :=
| AQ_Pre
| AQ_CZ_H1
| AQ_CZ_CNOT
| AQ_U1 (done : list u1_op)
| AQ_Meas (xa : bool)
| AQ_SU1 (xa xb : bool) (done : list u1_op)
| AQ_Done (xa xb : bool).

Inductive BQ_q :=
| BQ_Pre
| BQ_CZ_H1
| BQ_CZ_CNOT
| BQ_U1 (done : list u1_op)
| BQ_Meas (xb : bool)
| BQ_SU1 (xa xb : bool) (done : list u1_op)
| BQ_Done (xa xb : bool).

Inductive QGT_qstate :=
| Q_Prep (s_st : S_stage)
| Q_Run (aq : AQ_q) (bq : BQ_q).

Definition aq_alive (aq : AQ_q) : bool :=
  match aq with AQ_Pre | AQ_CZ_H1 | AQ_CZ_CNOT | AQ_U1 _ => true | _ => false end.
Definition bq_alive (bq : BQ_q) : bool :=
  match bq with BQ_Pre | BQ_CZ_H1 | BQ_CZ_CNOT | BQ_U1 _ => true | _ => false end.

Definition qgt_wa (N : nat) : nat := N.
Definition qgt_wb (N : nat) (aq : AQ_q) : nat := if aq_alive aq then S N else N.
Definition qgt_dim (N : nat) (aq : AQ_q) (bq : BQ_q) : nat :=
  N + (if aq_alive aq then 1 else 0) + (if bq_alive bq then 1 else 0).

Definition A_fac (N : nat) (aq : AQ_q) (bA b_qa : bool) (g : nat -> bool) : Complex.C :=
  let wa := qgt_wa N in
  match aq with
  | AQ_Pre => if Bool.eqb (g wa) b_qa then Complex.C1 else Complex.C0
  | AQ_CZ_H1 => apply_u1_fn OpH (fun x => if Bool.eqb x b_qa then Complex.C1 else Complex.C0) (g wa)
  | AQ_CZ_CNOT => apply_u1_fn OpH (fun x => if Bool.eqb x b_qa then Complex.C1 else Complex.C0) (xorb bA (g wa))
  | AQ_U1 done => eval_u1_fn done (fun x => (sgn_c (bA && b_qa) * (if Bool.eqb x b_qa then Complex.C1 else Complex.C0))%C) (g wa)
  | AQ_Meas xa => A_meas_val bA b_qa xa
  | AQ_SU1 xa xb done =>
      (eval_u1_fn done (fun _ => Complex.C1) bA * A_meas_val bA b_qa xa)%C
  | AQ_Done xa xb => A_final_val xa xb bA b_qa
  end.

Definition B_fac (N : nat) (aq : AQ_q) (bq : BQ_q) (bB b_qb : bool) (g : nat -> bool) : Complex.C :=
  let wb := qgt_wb N aq in
  match bq with
  | BQ_Pre => if Bool.eqb (g wb) b_qb then Complex.C1 else Complex.C0
  | BQ_CZ_H1 => apply_u1_fn OpH (fun x => if Bool.eqb x b_qb then Complex.C1 else Complex.C0) (g wb)
  | BQ_CZ_CNOT => apply_u1_fn OpH (fun x => if Bool.eqb x b_qb then Complex.C1 else Complex.C0) (xorb bB (g wb))
  | BQ_U1 done => eval_u1_fn done (fun x => (sgn_c (bB && b_qb) * (if Bool.eqb x b_qb then Complex.C1 else Complex.C0))%C) (g wb)
  | BQ_Meas xb => B_meas_val bB b_qb xb
  | BQ_SU1 xa xb done =>
      (eval_u1_fn done (fun _ => Complex.C1) bB * B_meas_val bB b_qb xb)%C
  | BQ_Done xa xb => B_final_val xa xb bB b_qb
  end.

(* Note: eval_u1_fn on a diagonal gate (S/Sdag) applied to (fun _ => C1) multiplies by the exact phase! *)
Lemma eval_S_phase : forall ops b,
  (ops = S_ops \/ ops = Sdag_ops) ->
  forall (f : bool -> Complex.C),
    eval_u1_fn ops f b =
      (eval_u1_fn ops (fun _ => Complex.C1) b * f b)%C.
Proof.
  intros ops b [->| ->] f; unfold S_ops, Sdag_ops; simpl; destruct b; lca.
Qed.

Definition qgt_qamp (N iA iB : nat) (v0 : state_vector N) (qst : QGT_qstate)
    (M : nat) (v : state_vector M) : Prop :=
  exists c : Complex.C, c <> Complex.C0 /\
  match qst with
  | Q_Prep S0 => M = N /\ forall g, amp M v g = (c * amp N v0 g)%C
  | Q_Prep (S1 _) => M = S N /\ forall g, amp M v g = (c * (if g N then Complex.C0 else amp N v0 g))%C
  | Q_Prep (S2 _ _) => M = S (S N) /\ forall g, amp M v g = (c * (if orb (g N) (g (S N)) then Complex.C0 else amp N v0 g))%C
  | Q_Prep (S3 _ _) => M = S (S N) /\ forall g, amp M v g = (c * (if g (S N) then Complex.C0 else amp N v0 g))%C
  | Q_Prep (S4 _ _) => M = S (S N) /\ forall g, amp M v g = (c * (if Bool.eqb (g N) (g (S N)) then amp N v0 g else Complex.C0))%C
  | Q_Prep (S_X _ _ done _) =>
      M = S (S N) /\ forall g, amp M v g =
        (c * amp N v0 g * eval_u1_fn done (fun x => if Bool.eqb (g N) x then Complex.C1 else Complex.C0) (g (S N)))%C
  | Q_Prep _ =>
      M = S (S N) /\ forall g, amp M v g =
        (c * amp N v0 g *
         ((if Bool.eqb (g N) false then Complex.C1 else Complex.C0) * (if Bool.eqb (g (S N)) true then Complex.C1 else Complex.C0) +
          (if Bool.eqb (g N) true then Complex.C1 else Complex.C0) * (if Bool.eqb (g (S N)) false then Complex.C1 else Complex.C0)))%C
  | Q_Run aq bq =>
      M = qgt_dim N aq bq /\
      forall g, amp M v g =
        (c * amp N v0 g *
         (A_fac N aq (g iA) false g * B_fac N aq bq (g iB) true g +
          A_fac N aq (g iA) true g * B_fac N aq bq (g iB) false g))%C
  end.

Definition qgt_inv (qs0 : quantum_state) (qA qB : qubit_reference) (iA iB : nat)
    (qs : quantum_state) (s : session) : Prop :=
  let N := qstate_dim qs0 in
  let v0 := qstate_vec qs0 in
  exists (s_st : S_stage) (e_st : E_stage) (a_st : A_stage) (b_st : B_stage) (qst : QGT_qstate),
    s Source = Some (proc_S s_st) /\
    s Env = Some (proc_E qA qB e_st) /\
    s Alice = Some (proc_A qA a_st) /\
    s Bob = Some (proc_B qB b_st) /\
    (forall pt, pt <> Source -> pt <> Env -> pt <> Alice -> pt <> Bob -> s pt = None) /\
    qgt_qamp N iA iB v0 qst (qstate_dim qs) (qstate_vec qs) /\
    match qst with
    | Q_Prep s_st' =>
        s_st = s_st' /\
        ((e_st = E0 /\ a_st = A0 /\ b_st = B0 /\ qstate_map qs qA = Some (Env, iA) /\ qstate_map qs qB = Some (Env, iB)) \/
         (e_st = E1 /\ a_st = A1 /\ b_st = B0 /\ qstate_map qs qA = Some (Alice, iA) /\ qstate_map qs qB = Some (Env, iB)) \/
         (e_st = E2 /\ a_st = A1 /\ b_st = B1 /\ qstate_map qs qA = Some (Alice, iA) /\ qstate_map qs qB = Some (Bob, iB))) /\
        match s_st' with
        | S0 => (forall r, r <> qA -> r <> qB -> qstate_map qs r = qstate_map qs0 r)
        | S1 qa => qstate_map qs0 qa = None /\ qa <> qA /\ qa <> qB /\ qstate_map qs qa = Some (Source, N) /\
            (forall r, r <> qA -> r <> qB -> r <> qa -> qstate_map qs r = qstate_map qs0 r)
        | S2 qa qb | S3 qa qb | S4 qa qb =>
            qstate_map qs0 qa = None /\ qstate_map qs0 qb = None /\
            qa <> qA /\ qa <> qB /\ qb <> qA /\ qb <> qB /\ qa <> qb /\
            qstate_map qs qa = Some (Source, N) /\ qstate_map qs qb = Some (Source, S N) /\
            (forall r, r <> qA -> r <> qB -> r <> qa -> r <> qb -> qstate_map qs r = qstate_map qs0 r)
        | S_X qa qb done rem =>
            rem <> nil /\ done ++ rem = X_ops /\
            qstate_map qs0 qa = None /\ qstate_map qs0 qb = None /\
            qa <> qA /\ qa <> qB /\ qb <> qA /\ qb <> qB /\ qa <> qb /\
            qstate_map qs qa = Some (Source, N) /\ qstate_map qs qb = Some (Source, S N) /\
            (forall r, r <> qA -> r <> qB -> r <> qa -> r <> qb -> qstate_map qs r = qstate_map qs0 r)
        | _ => False
        end
    | Q_Run aq bq =>
        exists qa qb oA oB oa ob,
          qstate_map qs0 qa = None /\ qstate_map qs0 qb = None /\
          qa <> qA /\ qa <> qB /\ qb <> qA /\ qb <> qB /\ qa <> qb /\
          (* Source sync *)
          ((s_st = S5 qa qb /\ oa = Source /\ ob = Source) \/
           (s_st = S6 qa qb /\ oa = Alice  /\ ob = Source) \/
           (s_st = S7       /\ oa = Alice  /\ ob = Bob)) /\
          (* Env sync *)
          (match e_st with
           | E0 => oA = Env /\ oB = Env /\ a_st = A0 /\ b_st = B0
           | E1 => oA = Alice /\ oB = Env /\ b_st = B0 /\ (match a_st with A0 | A11 => False | _ => True end)
           | E2 => oA = Alice /\ oB = Bob /\ (match a_st with A0 | A11 => False | _ => True end) /\ (match b_st with B0 | B11 => False | _ => True end)
           | E3 => oA = Env /\ oB = Bob /\ a_st = A11 /\ (match b_st with B0 | B11 => False | _ => True end)
           | E4 => oA = Env /\ oB = Env /\ a_st = A11 /\ b_st = B11
           end) /\
          (* Alice stage / aq sync *)
          (match aq with
           | AQ_Pre =>
               ((a_st = A0 /\ oa = Source) \/ (a_st = A1 /\ oa = Source) \/ (a_st = A2 qa /\ oa = Alice)) /\
               qstate_map qs qa = Some (oa, qgt_wa N)
           | AQ_CZ_H1 => a_st = A3 qa /\ oa = Alice /\ qstate_map qs qa = Some (Alice, qgt_wa N)
           | AQ_CZ_CNOT => a_st = A4 qa /\ oa = Alice /\ qstate_map qs qa = Some (Alice, qgt_wa N)
           | AQ_U1 done => exists rem,
               ((rem = nil /\ a_st = A5 qa) \/ (rem <> nil /\ a_st = A_u1 qa done rem)) /\
               done ++ rem = A_pre_ops /\ oa = Alice /\ qstate_map qs qa = Some (Alice, qgt_wa N)
           | AQ_Meas xa =>
               (a_st = A6 xa \/ a_st = A7 xa \/ exists xb, a_st = A8 xa xb) /\
               qstate_map qs qa = None
           | AQ_SU1 xa xb done => exists rem,
               rem <> nil /\ a_st = A9 xa xb done rem /\
               done ++ rem = (if Bool.eqb xa xb then Sdag_ops else S_ops) /\
               qstate_map qs qa = None
           | AQ_Done xa xb =>
               (a_st = A10 \/ a_st = A11) /\ qstate_map qs qa = None
           end) /\
          (* Bob stage / bq sync *)
          (match bq with
           | BQ_Pre =>
               ((b_st = B0 /\ ob = Source) \/ (b_st = B1 /\ ob = Source) \/ (b_st = B2 qb /\ ob = Bob)) /\
               qstate_map qs qb = Some (ob, qgt_wb N aq)
           | BQ_CZ_H1 => b_st = B3 qb /\ ob = Bob /\ qstate_map qs qb = Some (Bob, qgt_wb N aq)
           | BQ_CZ_CNOT => b_st = B4 qb /\ ob = Bob /\ qstate_map qs qb = Some (Bob, qgt_wb N aq)
           | BQ_U1 done => exists rem,
               ((rem = nil /\ b_st = B5 qb) \/ (rem <> nil /\ b_st = B_u1 qb done rem)) /\
               done ++ rem = B_pre_ops /\ ob = Bob /\ qstate_map qs qb = Some (Bob, qgt_wb N aq)
           | BQ_Meas xb =>
               (b_st = B6 xb \/ exists xa, b_st = B7 xa xb \/ b_st = B8 xa xb) /\
               qstate_map qs qb = None
           | BQ_SU1 xa xb done => exists rem,
               rem <> nil /\ b_st = B9 xa xb done rem /\
               done ++ rem = (if Bool.eqb xa xb then S_ops else Sdag_ops) /\
               qstate_map qs qb = None
           | BQ_Done xa xb =>
               (b_st = B10 \/ b_st = B11) /\ qstate_map qs qb = None
           end) /\
          (* Classical xa / xb cross-sync *)
          ((match a_st, b_st with
            | A7 xa, B7 xa' _ => xa' = xa
            | A7 _, _ => False
            | A8 xa xb, (B8 xa' xb' | B9 xa' xb' _ _) => xa' = xa /\ xb' = xb
            | A8 xa xb, (B10 | B11) => match bq with BQ_Done xa' xb' => xa' = xa /\ xb' = xb | _ => True end
            | A8 _ _, _ => False
            | A9 xa xb _ _, (B8 xa' xb' | B9 xa' xb' _ _) => xa' = xa /\ xb' = xb
            | A9 xa xb _ _, (B10 | B11) => match bq with BQ_Done xa' xb' => xa' = xa /\ xb' = xb | _ => True end
            | A9 _ _ _ _, _ => False
            | (A10 | A11), (B8 xa' xb' | B9 xa' xb' _ _) => match aq with AQ_Done xa xb => xa' = xa /\ xb' = xb | _ => True end
            | (A10 | A11), (B10 | B11) => True
            | (A10 | A11), _ => False
            | _, (B7 _ _ | B8 _ _ | B9 _ _ _ _ | B10 | B11) => False
            | _, _ => True
            end) /\
           (* Ensure AQ_Meas/AQ_SU1/AQ_Done xa,xb match BQ_Meas/BQ_SU1/BQ_Done xa,xb *)
           (match aq, bq with
            | AQ_SU1 xa xb _, BQ_SU1 xa' xb' _ => xa = xa' /\ xb = xb'
            | AQ_SU1 xa xb _, BQ_Done xa' xb' => xa = xa' /\ xb = xb'
            | AQ_Done xa xb, BQ_SU1 xa' xb' _ => xa = xa' /\ xb = xb'
            | AQ_Done xa xb, BQ_Done xa' xb' => xa = xa' /\ xb = xb'
            | AQ_Meas xa, BQ_SU1 xa' xb' _ => xa = xa'
            | AQ_Meas xa, BQ_Done xa' xb' => xa = xa'
            | AQ_SU1 xa xb _, BQ_Meas xb' => xb = xb'
            | AQ_Done xa xb, BQ_Meas xb' => xb = xb'
            | _, _ => True
            end)) /\
          (* Input qubits and spectators NEVER move! *)
          qstate_map qs qA = Some (oA, iA) /\
          qstate_map qs qB = Some (oB, iB) /\
          (forall r, r <> qA -> r <> qB -> r <> qa -> r <> qb -> qstate_map qs r = qstate_map qs0 r)
    end.

(** ** 4. Postcondition and Main Invariant Preservation *)

Lemma qgt_inv_nonrec : forall qs0 qA qB iA iB qs s,
  qgt_inv qs0 qA qB iA iB qs s ->
  forall pt P, s pt = Some P -> forall R, P <> p_rec R.
Proof.
  intros qs0 qA qB iA iB qs s [s_st [e_st [a_st [b_st [qst [HS [HE [HA [HB [Hnone _]]]]]]]]]] pt P Hp.
  destruct (participant_dec pt Source) as [->|H1]; [rewrite HS in Hp; inversion Hp; subst; apply proc_S_nonrec|].
  destruct (participant_dec pt Env) as [->|H2]; [rewrite HE in Hp; inversion Hp; subst; apply proc_E_nonrec|].
  destruct (participant_dec pt Alice) as [->|H3]; [rewrite HA in Hp; inversion Hp; subst; apply proc_A_nonrec|].
  destruct (participant_dec pt Bob) as [->|H4]; [rewrite HB in Hp; inversion Hp; subst; apply proc_B_nonrec|].
  rewrite Hnone in Hp by assumption; discriminate.
Qed.

Lemma qgt_inv_post : forall qs0 qA qB iA iB qs s,
  qgt_inv qs0 qA qB iA iB qs s ->
  finished s ->
  qA <> qB ->
  qstate_map qs0 qA = Some (Env, iA) ->
  qstate_map qs0 qB = Some (Env, iB) ->
  exists (Hdim : qstate_dim qs = qstate_dim qs0),
    equivalent (qstate_map qs) (qstate_map qs0) /\
    @ray_equiv (2 ^ qstate_dim qs0) 1
      (transport_state_vector Hdim (qstate_vec qs))
      (Mmult (cz_on_wires (qstate_dim qs0) iA iB) (qstate_vec qs0)).
Proof.
  intros qs0 qA qB iA iB qs s [s_st [e_st [a_st [b_st [qst [HS [HE [HA [HB [Hnone [Hqamp Hst]]]]]]]]]]] Hfin HqAB HqA0 HqB0.
  assert (HiA_lt : iA < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 qA Env iA HqA0).
  assert (HiB_lt : iB < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 qB Env iB HqB0).
  assert (HiAB : iA <> iB) by (intro Heq; subst iB; apply HqAB; exact (quantum_map_lookup_unique _ (proj2_sig (projT1 qs0)) qA qB Env Env iA HqA0 HqB0)).
  assert (Hend_S : exists lz, proc_S s_st = p_end lz)
    by (destruct (Hfin Source _ HS) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_S_nonrec s_st)))).
  assert (Hend_E : exists lz, proc_E qA qB e_st = p_end lz)
    by (destruct (Hfin Env _ HE) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_E_nonrec qA qB e_st)))).
  assert (Hend_A : exists lz, proc_A qA a_st = p_end lz)
    by (destruct (Hfin Alice _ HA) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_A_nonrec qA a_st)))).
  assert (Hend_B : exists lz, proc_B qB b_st = p_end lz)
    by (destruct (Hfin Bob _ HB) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_B_nonrec qB b_st)))).
  destruct qst as [s_st'|aq bq].
  - destruct Hst as [-> [_ Hrest]]; destruct s_st';
      try contradiction;
      destruct Hend_S as [? ?]; unfold QGT.P_S in *; simpl in *; try discriminate;
      destruct rem as [|[]]; simpl in *; discriminate.
  - destruct Hst as [qa [qb [oA [oB [oa [ob [Hqa0 [Hqb0 [HqaA [HqaB [HqbA [HqbB [Hqab [Hsrc [Henv [Ha_s [Hb_s [Hcl [HqA_lk [HqB_lk Hspec]]]]]]]]]]]]]]]]]]]].
    unfold QGT.P_S, QGT.P_E, QGT.P_A, QGT.P_B in *.
    destruct s_st; try (destruct Hend_S as [? ?]; simpl in *; try discriminate; destruct rem as [|[]]; simpl in *; discriminate).
    destruct e_st; try (destruct Hend_E as [? ?]; simpl in *; discriminate).
    destruct a_st; try (destruct Hend_A as [? ?]; simpl in *; try discriminate; destruct rem as [|[]]; simpl in *; discriminate).
    destruct b_st; try (destruct Hend_B as [? ?]; simpl in *; try discriminate; destruct rem as [|[]]; simpl in *; discriminate).
    destruct aq as [| | | | | |xa xb]; repeat match goal with H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end; try discriminate.
    destruct bq as [| | | | | |xa' xb']; repeat match goal with H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end; try discriminate.
    subst.
    destruct Hqamp as [cc [Hcc [Hdim Hamp]]].
    unfold qgt_dim in Hdim; simpl in Hdim; rewrite !Nat.add_0_r in Hdim.
    destruct (qgt_terminal_cancel xa' xb') as [cend [Hcend Hcancel]].
    exists Hdim; split.
    + apply quantum_map_eq_of_pointwise; intro r.
      destruct (qr_dec r qA) as [->|HrA]; [rewrite HqA_lk, HqA0; reflexivity|].
      destruct (qr_dec r qB) as [->|HrB]; [rewrite HqB_lk, HqB0; reflexivity|].
      destruct (qr_dec r qa) as [->|Hra]; [rewrite Hqa0; assumption|].
      destruct (qr_dec r qb) as [->|Hrb]; [rewrite Hqb0; assumption|].
      exact (Hspec r HrA HrB Hra Hrb).
    + apply ray_equiv_of_amp with (c := (cc * cend)%C).
      * apply WF_transport_state_vector; exact (proj1 (proj2_sig (projT2 qs))).
      * apply WF_mult; [unfold cz_on_wires; apply WF_uc_eval|exact (proj1 (proj2_sig (projT2 qs0)))].
      * apply Cmult_neq_0; [exact Hcc|exact Hcend].
      * intro g.
        rewrite amp_transport_state_vector.
        rewrite amp_cz_on_wires by assumption.
        pose proof (Hamp g) as H1; unfold qgt_dim in H1; simpl in H1; try rewrite !Nat.add_0_r in H1.
        rewrite H1; unfold A_fac, B_fac.
        replace (A_final_val xa' xb' (g iA) false * B_final_val xa' xb' (g iB) true +
                 A_final_val xa' xb' (g iA) true * B_final_val xa' xb' (g iB) false)%C
          with (cend * (if andb (g iA) (g iB) then (-Complex.C1)%C else Complex.C1))%C
          by (symmetry; exact (Hcancel (g iA) (g iB))).
        lca.
Qed.

Lemma qgt_inv_step : forall qs0 qA qB iA iB actions end_state pi,
  qA <> qB ->
  qstate_map qs0 qA = Some (Env, iA) ->
  qstate_map qs0 qB = Some (Env, iB) ->
  forall qs s,
    qgt_inv qs0 qA qB iA iB qs s ->
    multistep (qs, s) actions end_state pi ->
    finished (snd end_state) ->
    exists (Hdim : qstate_dim (fst end_state) = qstate_dim qs0),
      equivalent (qstate_map (fst end_state)) (qstate_map qs0) /\
      @ray_equiv (2 ^ qstate_dim qs0) 1
        (transport_state_vector Hdim (qstate_vec (fst end_state)))
        (Mmult (cz_on_wires (qstate_dim qs0) iA iB) (qstate_vec qs0)).
Proof.
  intros qs0 qA qB iA iB actions end_state pi HqAB HqA0 HqB0.
  assert (HiA_lt : iA < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 qA Env iA HqA0).
  assert (HiB_lt : iB < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 qB Env iB HqB0).
  assert (HiAB : iA <> iB) by (intro Heq; subst iB; apply HqAB; exact (quantum_map_lookup_unique _ (proj2_sig (projT1 qs0)) qA qB Env Env iA HqA0 HqB0)).
  revert pi; induction actions as [|act la IH]; intros pi qs s Hinv Hms Hfin.
  - inversion Hms as [? ? s' Heq|]; subst.
    assert (Hinv' : qgt_inv qs0 qA qB iA iB qs s').
    { destruct Hinv as [s_st [e_st [a_st [b_st [qst [HS [HE [HA [HB [Hnone Hrest]]]]]]]]]].
      exists s_st, e_st, a_st, b_st, qst.
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HS|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HE|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HA|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HB|].
      split; [intros pt H1 H2 H3 H4; rewrite (equivalent_lookup _ _ _ Heq); exact (Hnone pt H1 H2 H3 H4)|].
      exact Hrest. }
    exact (qgt_inv_post qs0 qA qB iA iB qs s' Hinv' Hfin HqAB HqA0 HqB0).
  - inversion Hms as [|? [qs' s'] ? r1 r2 ? ? Hstep Htail]; subst.
    assert (Hnr := qgt_inv_nonrec qs0 qA qB iA iB qs s Hinv).
    assert (Hpres := step_participants_present qs s act qs' s' r1 Hstep).
    destruct Hinv as [s_st [e_st [a_st [b_st [qst [HS [HE [HA [HB [Hnone [Hqamp Hst]]]]]]]]]]].
    assert (Hact : match act with
                   | Tau pt => pt = Source \/ pt = Env \/ pt = Alice \/ pt = Bob
                   | Transmit p1 p2 _ _ =>
                       (p1 = Source \/ p1 = Env \/ p1 = Alice \/ p1 = Bob) /\
                       (p2 = Source \/ p2 = Env \/ p2 = Alice \/ p2 = Bob)
                   end).
    { destruct act as [pt|p1 p2 l v]; simpl in Hpres.
      - destruct (participant_dec pt Source); auto; destruct (participant_dec pt Env); auto;
        destruct (participant_dec pt Alice); auto; destruct (participant_dec pt Bob); auto;
        exfalso; apply Hpres; exact (Hnone pt n n0 n1 n2).
      - destruct Hpres as [H1 H2]; split;
        [destruct (participant_dec p1 Source); auto; destruct (participant_dec p1 Env); auto;
         destruct (participant_dec p1 Alice); auto; destruct (participant_dec p1 Bob); auto;
         exfalso; apply H1; exact (Hnone p1 n n0 n1 n2)
        |destruct (participant_dec p2 Source); auto; destruct (participant_dec p2 Env); auto;
         destruct (participant_dec p2 Alice); auto; destruct (participant_dec p2 Bob); auto;
         exfalso; apply H2; exact (Hnone p2 n n0 n1 n2)]. }
    Ltac qgt_bad_tau :=
      unfold QGT.P_S, QGT.P_E, QGT.P_A, QGT.P_B in *; simpl in *;
      match goal with
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_end _) |- _ =>
          exfalso; exact (step_end_inv _ _ _ _ _ _ _ Hp H)
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_send _ _ _ _) |- _ =>
          exfalso; exact (step_send_tau_inv _ _ _ _ _ _ _ _ _ _ Hp H)
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_recv _ _) |- _ =>
          exfalso; exact (step_recv_tau_inv _ _ _ _ _ _ _ _ Hp H)
      end.
    Ltac qgt_bad_tx Hnr :=
      unfold QGT.P_S, QGT.P_E, QGT.P_A, QGT.P_B in *; simpl in *;
      repeat match goal with H : ?s _ = Some (run_u1 ?ops _ _) |- _ => is_var ops; destruct ops as [|[]]; [contradiction | simpl in H | simpl in H | simpl in H] end;
      match goal with
      | H : step (_, _) (Transmit ?p ?p _ _) _ _, H1 : ?s ?p = Some ?P1 |- _ =>
          destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P1 H H1 H1 (Hnr _ _ H1) (Hnr _ _ H1))
            as [? [? [? [? ?]]]]; unfold Source, Env, Alice, Bob in *; discriminate
      | H : step (_, _) (Transmit ?p1 ?p2 _ _) _ _, H1 : ?s ?p1 = Some ?P1, H2 : ?s ?p2 = Some ?P2 |- _ =>
          destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P2 H H1 H2 (Hnr _ _ H1) (Hnr _ _ H2))
            as [? [? [? [? ?]]]]; unfold Source, Env, Alice, Bob in *; discriminate
      end.
    Ltac qgt_none Hstep Hnone :=
      intros pt H1 H2 H3 H4;
      match type of Hstep with
      | step (_, _) (Tau _) _ _ => eapply step_other_none_tau; [exact Hstep|exact (Hnone pt H1 H2 H3 H4)]
      | step (_, _) (Transmit _ _ _ _) _ _ => eapply step_other_none_tx; [exact Hstep|exact (Hnone pt H1 H2 H3 H4)]
      end.
    Ltac qgt_nonrec_goal :=
      intro R;
      repeat match goal with
      | |- run_u1 ?ops _ _ <> _ => is_var ops; destruct ops as [|[]]
      | |- run_u1 (?o :: _) _ _ <> _ => is_var o; destruct o
      end;
      unfold QGT.P_S, QGT.P_E, QGT.P_A, QGT.P_B; simpl; try discriminate;
      try (apply proc_S_nonrec || apply proc_E_nonrec || apply proc_A_nonrec || apply proc_B_nonrec).
    Ltac qgt_unf_one Hunf Hnr :=
      rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr);
      [repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption |
       qgt_nonrec_goal].
    Ltac qgt_unf_two p1 p2 Hunf Hnr :=
      rewrite (unfoldM_nonrec_eq _ _ Hunf ltac:(intros pt0 P0 Hp0;
        destruct (participant_dec pt0 p1); [subst; rewrite insert_eq in Hp0; inversion Hp0; subst P0; qgt_nonrec_goal |
        rewrite insert_neq in Hp0 by congruence;
        destruct (participant_dec pt0 p2); [subst; rewrite insert_eq in Hp0; inversion Hp0; subst P0; qgt_nonrec_goal |
        rewrite insert_neq in Hp0 by congruence; exact (Hnr _ _ Hp0)]]));
      repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption.
    Ltac qgt_split_inv := split; [|split; [|split; [|split; [|split; [|split]]]]].
    destruct qst as [s_st'|aq bq].
    - (* Q_Prep s_st' *)
      destruct Hst as [<- [Heab Hmap]].
      destruct Hqamp as [cc [Hcc Hqamp_st]].
      destruct act as [pt|p1 p2 l v].
      + (* Tau: only Source steps in Q_Prep *)
        destruct Hact as [->|[->|[->| ->]]]; simpl in HS, HE, HA, HB;
          try (destruct Heab as [[-> [-> [-> _]]]|[[-> [-> [-> _]]]|[-> [-> [-> _]]]]]; simpl in HE, HA, HB; qgt_bad_tau);
          try qgt_bad_tau.
        destruct s_st as [|qa|qa qb|qa qb|qa qb|qa qb done rem|qa qb|qa qb|]; simpl in HS; try qgt_bad_tau; try contradiction;
          destruct Hqamp_st as [Hdim0 Hamp0].
        * (* S0 -> S1 qa *)
          destruct Heab as [[Hea [Haa [Hbb [HqA HqB]]]]|[[Hea [Haa [Hbb [HqA HqB]]]]|[Hea [Haa [Hbb [HqA HqB]]]]]];
            destruct (step_newq_amp qs s Source _ qs' s' r1 HS Hstep) as [qa [Hfresh [Hdim1 [Hqa1 [Hneq1 [Hamp1 [Hunf _]]]]]]];
            (assert (HqaA : qa <> qA) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (qA, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) qA _)); exact HqA]);
             assert (HqaB : qa <> qB) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (qB, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) qB _)); exact HqB]);
             assert (Hqa0 : qstate_map qs0 qa = None) by (destruct (qstate_map qs0 qa) as [v'|] eqn:Ev; [exfalso; apply Hfresh; apply in_map_iff; exists (qa, v'); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) qa v')); rewrite Hmap; [exact Ev|exact HqaA|exact HqaB]]|reflexivity]);
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin];
             exists (S1 qa), e_st, a_st, b_st, (Q_Prep (S1 qa)); qgt_split_inv;
             [qgt_unf_one Hunf Hnr|qgt_unf_one Hunf Hnr|qgt_unf_one Hunf Hnr|qgt_unf_one Hunf Hnr|qgt_none Hstep Hnone
             |exists cc; split; [exact Hcc|split; [lia|intro g]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hamp0, Hdim0; destruct (g (qstate_dim qs0)); lca]
             |split; [reflexivity|split; [first [left; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; assumption]|right; left; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; assumption]|right; right; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; assumption]] | repeat split; try assumption; try (rewrite Hdim0 in Hqa1; exact Hqa1); intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by exact Hr3; exact (Hmap r' Hr1 Hr2)]]]).
        * (* S1 qa -> S2 qa qb *)
          destruct Hmap as [Hqa0 [HqaA [HqaB [Hqa Hspec]]]].
          destruct Heab as [[Hea [Haa [Hbb [HqA HqB]]]]|[[Hea [Haa [Hbb [HqA HqB]]]]|[Hea [Haa [Hbb [HqA HqB]]]]]];
            destruct (step_newq_amp qs s Source _ qs' s' r1 HS Hstep) as [qb [Hfresh [Hdim1 [Hqb1 [Hneq1 [Hamp1 [Hunf _]]]]]]];
            (assert (HqbA : qb <> qA) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (qA, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) qA _)); exact HqA]);
             assert (HqbB : qb <> qB) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (qB, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) qB _)); exact HqB]);
             assert (Hqab : qa <> qb) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (qb, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) qb _)); exact Hqa]);
             assert (Hqb0 : qstate_map qs0 qb = None) by (destruct (qstate_map qs0 qb) as [v'|] eqn:Ev; [exfalso; apply Hfresh; apply in_map_iff; exists (qb, v'); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) qb v')); rewrite Hspec; [exact Ev|exact HqbA|exact HqbB|congruence]]|reflexivity]);
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin];
             exists (S2 qa qb), e_st, a_st, b_st, (Q_Prep (S2 qa qb)); qgt_split_inv;
             [qgt_unf_one Hunf Hnr|qgt_unf_one Hunf Hnr|qgt_unf_one Hunf Hnr|qgt_unf_one Hunf Hnr|qgt_none Hstep Hnone
             |exists cc; split; [exact Hcc|split; [lia|intro g]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hamp0, Hdim0; destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca]
             |split; [reflexivity|split; [first [left; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; assumption]|right; left; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; assumption]|right; right; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; assumption]] | repeat split; try assumption; try (rewrite Hneq1 by exact Hqab; exact Hqa); try (rewrite Hdim0 in Hqb1; exact Hqb1); intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by exact Hr4; exact (Hspec r' Hr1 Hr2 Hr3)]]]).
        * (* S2: H qa *)
          destruct Hmap as [Hqa0 [Hqb0 [HqaA [HqaB [HqbA [HqbB [Hqab [Hqa [Hqb Hspec]]]]]]]]].
          destruct (step_unitary_1_amp qs s Source UH qa _ qs' s' r1 Source (qstate_dim qs0) HS Hqa Hstep)
            as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S3 qa qb), e_st, a_st, b_st, (Q_Prep (S3 qa qb)); repeat split; try assumption;
            try (qgt_unf_one Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists (cc * inv_sqrt2)%C; split; [apply Cmult_neq_0; [exact Hcc|exact inv_sqrt2_neq0]|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UH by lia.
             rewrite Hdim0 in Hamp0; rewrite !Hamp0.
             rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) false) g) by (intros; apply upd_bit_neq; lia).
             rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) true) g) by (intros; apply upd_bit_neq; lia).
             rewrite !upd_bit_eq, !upd_bit_neq by lia.
             destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca.
          -- destruct Heab as [[-> [-> [-> [HqA HqB]]]]|[[-> [-> [-> [HqA HqB]]]]|[-> [-> [-> [HqA HqB]]]]]];
               [left|right; left|right; right]; repeat split; try reflexivity; rewrite Hmap1; assumption.
          -- rewrite Hmap1; exact Hqa.
          -- rewrite Hmap1; exact Hqb.
          -- intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap1; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* S3: CNOT qa qb *)
          destruct Hmap as [Hqa0 [Hqb0 [HqaA [HqaB [HqbA [HqbB [Hqab [Hqa [Hqb Hspec]]]]]]]]].
          destruct (step_unitary_2_amp qs s Source UCNOT qa qb _ qs' s' r1 Source (qstate_dim qs0) Source (S (qstate_dim qs0)) HS Hqa Hqb Hstep)
            as [Hdim1 [_ [_ [_ [_ [Hmap1 [Hamp1 [Hunf _]]]]]]]].
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S4 qa qb), e_st, a_st, b_st, (Q_Prep (S4 qa qb)); repeat split; try assumption;
            try (qgt_unf_one Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UCNOT by lia.
             rewrite Hdim0 in Hamp0; rewrite Hamp0.
             destruct (g (qstate_dim qs0)) eqn:E1; simpl.
             ++ rewrite upd_bit_eq.
                rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (S (qstate_dim qs0)) (negb (g (S (qstate_dim qs0))))) g) by (intros; apply upd_bit_neq; lia).
                destruct (g (S (qstate_dim qs0))); simpl; lca.
             ++ destruct (g (S (qstate_dim qs0))); simpl; lca.
          -- destruct Heab as [[-> [-> [-> [HqA HqB]]]]|[[-> [-> [-> [HqA HqB]]]]|[-> [-> [-> [HqA HqB]]]]]];
               [left|right; left|right; right]; repeat split; try reflexivity; rewrite Hmap1; assumption.
          -- rewrite Hmap1; exact Hqa.
          -- rewrite Hmap1; exact Hqb.
          -- intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap1; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* S4: first OpH of X qb -> S_X *)
          destruct Hmap as [Hqa0 [Hqb0 [HqaA [HqaB [HqbA [HqbB [Hqab [Hqa [Hqb Hspec]]]]]]]]].
          destruct (step_unitary_1_amp qs s Source UH qb _ qs' s' r1 Source (S (qstate_dim qs0)) HS Hqb Hstep)
            as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S_X qa qb (OpH :: nil) (OpS :: OpS :: OpH :: nil)), e_st, a_st, b_st, (Q_Prep (S_X qa qb (OpH :: nil) (OpS :: OpS :: OpH :: nil))); repeat split; try assumption; try discriminate;
            try (qgt_unf_one Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UH by lia.
             rewrite Hdim0 in Hamp0; rewrite !Hamp0, !upd_bit_neq by lia.
             rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (S (qstate_dim qs0)) false) g) by (intros; apply upd_bit_neq; lia).
             rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (S (qstate_dim qs0)) true) g) by (intros; apply upd_bit_neq; lia).
             rewrite !upd_bit_eq, !upd_bit_neq by lia; destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca.
          -- destruct Heab as [[-> [-> [-> [HqA HqB]]]]|[[-> [-> [-> [HqA HqB]]]]|[-> [-> [-> [HqA HqB]]]]]];
               [left|right; left|right; right]; repeat split; try reflexivity; rewrite Hmap1; assumption.
          -- rewrite Hmap1; exact Hqa.
          -- rewrite Hmap1; exact Hqb.
          -- intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap1; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* S_X qa qb done rem *)
          destruct Hmap as [Hrem_ne [Hops [Hqa0 [Hqb0 [HqaA [HqaB [HqbA [HqbB [Hqab [Hqa [Hqb Hspec]]]]]]]]]]].
          destruct rem as [|op rem']; [simpl in HS; qgt_bad_tau|].
          assert (Hstep_u : exists (Hdim1 : qstate_dim qs' = qstate_dim qs),
            qstate_map qs' = qstate_map qs /\
            (forall g, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g =
               amp (qstate_dim qs)
                 (uc_eval (match op with
                           | OpH => @SQIR.H (qstate_dim qs) (S (qstate_dim qs0))
                           | OpS => @SQIR.P (qstate_dim qs) (S (qstate_dim qs0))
                           | OpT => @SQIR.T (qstate_dim qs) (S (qstate_dim qs0))
                           end) × qstate_vec qs) g) /\
            unfoldM (insert s Source (run_u1 rem' qb (Alice .+ QGT.l_a_in <. Val (QVal qa) .>; (Bob .+ QGT.l_b_in <. Val (QVal qb) .>; (p_end nil))))) s').
          { destruct op; simpl in HS;
            destruct (step_unitary_1_amp qs s Source _ qb _ qs' s' r1 Source (S (qstate_dim qs0)) HS Hqb Hstep)
              as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]];
            exists Hdim1; repeat split; assumption. }
          destruct Hstep_u as [Hdim1 [Hmap1 [Hamp1 Hunf]]].
          assert (Hamp_step : forall g, amp (S (S (qstate_dim qs0))) (transport_state_vector (eq_trans Hdim1 Hdim0) (qstate_vec qs')) g =
            (cc * amp (qstate_dim qs0) (qstate_vec qs0) g *
             eval_u1_fn (done ++ op :: nil) (fun x => if Bool.eqb (g (qstate_dim qs0)) x then Complex.C1 else Complex.C0) (g (S (qstate_dim qs0))))%C).
          { intro g; rewrite amp_transport_state_vector; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1.
            rewrite H1, Hdim0, eval_u1_fn_app.
            rewrite Hdim0 in Hamp0.
            destruct op; simpl.
            - rewrite amp_UH by lia; rewrite !Hamp0, !upd_bit_neq by lia.
              rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (S (qstate_dim qs0)) false) g) by (intros; apply upd_bit_neq; lia).
              rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (S (qstate_dim qs0)) true) g) by (intros; apply upd_bit_neq; lia).
              rewrite !upd_bit_eq, !upd_bit_neq by lia; lca.
            - rewrite amp_US by lia; rewrite Hamp0; lca.
            - rewrite amp_UT by lia; rewrite Hamp0; lca. }
          destruct rem' as [|op2 rem2].
          -- (* Finished X qb -> enter Q_Run AQ_Pre BQ_Pre! *)
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists (S5 qa qb), e_st, a_st, b_st, (Q_Run AQ_Pre BQ_Pre); repeat split; try assumption;
               try (qgt_unf_one Hunf Hnr).
             ++ qgt_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [unfold qgt_dim; simpl; lia|intro g]].
                pose proof (Hamp_step g) as Hs1; rewrite amp_transport_state_vector in Hs1.
                rewrite Hs1, Hops; unfold X_ops; rewrite eval_u1_X.
                unfold A_fac, B_fac, qgt_wa, qgt_wb; simpl.
                destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca.
             ++ exists qa, qb, (match e_st with E0 => Env | _ => Alice end), (match e_st with E2 => Bob | _ => Env end), Source, Source; repeat split; try assumption.
                ** left; auto.
                ** destruct Heab as [[-> [-> [-> _]]]|[[-> [-> [-> _]]]|[-> [-> [-> _]]]]]; simpl; auto.
                ** destruct Heab as [[-> [-> [-> _]]]|[[-> [-> [-> _]]]|[-> [-> [-> _]]]]]; [left|right; left|right; left]; auto.
                ** unfold qgt_wa; rewrite Hmap1; exact Hqa.
                ** destruct Heab as [[-> [-> [-> _]]]|[[-> [-> [-> _]]]|[-> [-> [-> _]]]]]; [left|left|right; left]; auto.
                ** unfold qgt_wb; simpl; rewrite Hmap1; exact Hqb.
                ** destruct Heab as [[-> [-> [-> _]]]|[[-> [-> [-> _]]]|[-> [-> [-> _]]]]]; simpl; auto.
                ** destruct Heab as [[-> [-> [-> [HqA _]]]]|[[-> [-> [-> [HqA _]]]]|[-> [-> [-> [HqA _]]]]]]; rewrite Hmap1; exact HqA.
                ** destruct Heab as [[-> [-> [-> [_ HqB]]]]|[[-> [-> [-> [_ HqB]]]]|[-> [-> [-> [_ HqB]]]]]]; rewrite Hmap1; exact HqB.
                ** intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap1; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
          -- (* Stay in S_X *)
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists (S_X qa qb (done ++ op :: nil) (op2 :: rem2)), e_st, a_st, b_st, (Q_Prep (S_X qa qb (done ++ op :: nil) (op2 :: rem2))); repeat split; try assumption; try discriminate;
               try (qgt_unf_one Hunf Hnr).
             ++ qgt_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [lia|intro g]].
                pose proof (Hamp_step g) as Hs1; rewrite amp_transport_state_vector in Hs1; exact Hs1.
             ++ destruct Heab as [[-> [-> [-> [HqA HqB]]]]|[[-> [-> [-> [HqA HqB]]]]|[-> [-> [-> [HqA HqB]]]]]];
                  [left|right; left|right; right]; repeat split; try reflexivity; rewrite Hmap1; assumption.
             ++ rewrite <- app_assoc; exact Hops.
             ++ rewrite Hmap1; exact Hqa.
             ++ rewrite Hmap1; exact Hqb.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap1; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
      + (* Transmit during Q_Prep: Env -> Alice (qA) or Env -> Bob (qB) *)
        destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]];
          simpl in HS, HE, HA, HB;
          try (destruct Heab as [[-> [-> [-> _]]]|[[-> [-> [-> _]]]|[-> [-> [-> _]]]]]; simpl in HE, HA, HB; qgt_bad_tx Hnr);
          try (destruct s_st; simpl in HS; try contradiction; try (destruct rem as [|[]]; simpl in HS); try (destruct Hmap as [Hrem_ne _]; exfalso; exact (Hrem_ne eq_refl));
               destruct Heab as [[-> [-> [-> _]]]|[[-> [-> [-> _]]]|[-> [-> [-> _]]]]]; simpl in HE, HA, HB; qgt_bad_tx Hnr);
          try (destruct s_st; simpl in HS; try contradiction; try (destruct rem as [|[]]; simpl in HS); try (destruct Hmap as [Hrem_ne _]; exfalso; exact (Hrem_ne eq_refl)); qgt_bad_tx Hnr);
          try qgt_bad_tx Hnr.
        * (* Env -> Alice (qA) *)
          destruct Heab as [[-> [-> [-> [HqA HqB]]]]|[[-> [-> [-> _]]]|[-> [-> [-> _]]]]]; simpl in HE, HA; try qgt_bad_tx Hnr.
          destruct (step_comm_Q_val qs s Env Alice l QGT.l_A_in v qA qs' s' r1 _ _ HE HA Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [HqA' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite HqA in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists s_st, E1, A1, B0, (Q_Prep s_st); repeat split; try (qgt_unf_two Env Alice Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|destruct s_st; try contradiction; (destruct Hqamp_st as [Hdim0 Hamp0]; split; [lia|intro g; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g)])].
          -- right; left; repeat split; try reflexivity; [exact HqA'|rewrite Hneq1 by congruence; exact HqB].
          -- destruct s_st; try contradiction; repeat match goal with H : _ /\ _ |- _ => destruct H end;
               repeat split; try assumption; try (rewrite Hneq1 by congruence; assumption);
               intros; rewrite Hneq1 by congruence; auto.
        * (* Env -> Bob (qB) *)
          destruct Heab as [[-> [-> [-> _]]]|[[-> [-> [-> [HqA HqB]]]]|[-> [-> [-> _]]]]]; simpl in HE, HB; try qgt_bad_tx Hnr.
          destruct (step_comm_Q_val qs s Env Bob l QGT.l_B_in v qB qs' s' r1 _ _ HE HB Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [HqB' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite HqB in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists s_st, E2, A1, B1, (Q_Prep s_st); repeat split; try (qgt_unf_two Env Bob Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|destruct s_st; try contradiction; (destruct Hqamp_st as [Hdim0 Hamp0]; split; [lia|intro g; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g)])].
          -- right; right; repeat split; try reflexivity; [rewrite Hneq1 by congruence; exact HqA|exact HqB'].
          -- destruct s_st; try contradiction; repeat match goal with H : _ /\ _ |- _ => destruct H end;
               repeat split; try assumption; try (rewrite Hneq1 by congruence; assumption);
               intros; rewrite Hneq1 by congruence; auto.
    - (* Q_Run aq bq *)
      Ltac qgt_match_disj :=
        first [solve [left; repeat split; (reflexivity || assumption)]
              |solve [right; left; repeat split; (reflexivity || assumption)]
              |solve [right; right; repeat split; (reflexivity || assumption)]
              |solve [right; eexists; left; reflexivity]
              |solve [right; eexists; right; reflexivity]
              |solve [right; right; eexists; reflexivity]
              |solve [right; repeat split; (reflexivity || assumption || discriminate)]].
      destruct Hst as [qa [qb [oA [oB [oa [ob [Hqa0 [Hqb0 [HqaA [HqaB [HqbA [HqbB [Hqab
        [Hsrc [Henv [Ha_s [Hb_s [[Hcl1 Hcl2] [HqA_lk [HqB_lk Hspec]]]]]]]]]]]]]]]]]]]].
      destruct Hqamp as [cc [Hcc [Hdim0 Hamp0]]].
      assert (Hdim_geA : qgt_wa (qstate_dim qs0) < qstate_dim qs \/ aq_alive aq = false)
        by (destruct aq; simpl; unfold qgt_dim, qgt_wa in *; simpl in *; lia || auto).
      destruct act as [pt|p1 p2 l v].
      + (* Tau in Q_Run: only Alice or Bob *)
        destruct Hact as [->|[->|[->| ->]]].
        * destruct Hsrc as [[-> _]|[[-> _]|[-> _]]]; simpl in HS; qgt_bad_tau.
        * destruct e_st; simpl in HE; qgt_bad_tau.
        * (* Tau Alice *)
          destruct aq as [| | |done|xa|xa xb done|xa xb].
          -- (* AQ_Pre: H qa (1st gate of CZ) *)
             destruct Ha_s as [[[-> _]|[[-> _]|[-> ->]]] Hqa_lk]; simpl in HA; try qgt_bad_tau.
             destruct (step_unitary_1_amp qs s Alice UH qa _ qs' s' r1 Alice (qstate_dim qs0) HA Hqa_lk Hstep)
               as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, e_st, (A3 qa), b_st, (Q_Run AQ_CZ_H1 bq); repeat split; try (qgt_unf_one Hunf Hnr).
             ++ qgt_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UH by (unfold qgt_dim; simpl; lia).
                rewrite Hdim0 in Hamp0; rewrite !Hamp0, !upd_bit_neq by (unfold qgt_wb; simpl; lia).
                assert (Hv0 : forall b0, amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) b0) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                  by (intro b0; apply amp_ext; intros; apply upd_bit_neq; lia).
                assert (HB_inv : forall b0 bqb, B_fac (qstate_dim qs0) AQ_Pre bq (g iB) bqb (upd_bit g (qstate_dim qs0) b0) = B_fac (qstate_dim qs0) AQ_CZ_H1 bq (g iB) bqb g).
                { intros b0 bqb; destruct bq; unfold B_fac, qgt_wb; simpl; rewrite ?upd_bit_neq by lia; reflexivity. }
                rewrite !Hv0, !HB_inv; unfold A_fac, qgt_wa; simpl; rewrite !upd_bit_eq; lca.
             ++ exists qa, qb, oA, oB, Alice, ob; repeat split; try assumption;
                  try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                  try (rewrite Hmap1; exact Hqa_lk);
                  try (rewrite Hmap1; exact Hb_s); try (destruct b_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                  try (rewrite Hmap1; assumption).
          -- (* AQ_CZ_H1: CNOT qA qa (2nd gate of CZ) *)
             destruct Ha_s as [-> [-> Hqa_lk]].
             assert (HoA : oA = Alice) by (destruct e_st; simpl in Henv; intuition (discriminate || contradiction)); subst oA.
             destruct (step_unitary_2_amp qs s Alice UCNOT qA qa _ qs' s' r1 Alice iA Alice (qstate_dim qs0) HA HqA_lk Hqa_lk Hstep)
               as [Hdim1 [_ [_ [_ [_ [Hmap1 [Hamp1 [Hunf _]]]]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, e_st, (A4 qa), b_st, (Q_Run AQ_CZ_CNOT bq); repeat split; try (qgt_unf_one Hunf Hnr).
             ++ qgt_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UCNOT by (unfold qgt_dim; simpl; lia).
                rewrite Hdim0 in Hamp0.
                destruct (g iA) eqn:EgiA.
                ** rewrite Hamp0.
                   assert (Hv0 : amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) (negb (g (qstate_dim qs0)))) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                     by (apply amp_ext; intros; apply upd_bit_neq; lia).
                   assert (HB_inv : forall bqb, B_fac (qstate_dim qs0) AQ_CZ_H1 bq (g iB) bqb (upd_bit g (qstate_dim qs0) (negb (g (qstate_dim qs0)))) = B_fac (qstate_dim qs0) AQ_CZ_CNOT bq (g iB) bqb g).
                   { intro bqb; destruct bq; unfold B_fac, qgt_wb; simpl; rewrite ?upd_bit_neq by lia; reflexivity. }
                   rewrite !upd_bit_neq by lia; rewrite Hv0, !HB_inv; unfold A_fac, qgt_wa; simpl; rewrite upd_bit_eq; rewrite ?EgiA; destruct (g (qstate_dim qs0)); simpl; lca.
                ** rewrite Hamp0; unfold A_fac, B_fac, qgt_wa, qgt_wb; simpl; rewrite ?EgiA; destruct (g (qstate_dim qs0)); simpl; lca.
             ++ exists qa, qb, Alice, oB, Alice, ob; repeat split; try assumption;
                  try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                  try (rewrite Hmap1; exact Hqa_lk);
                  try (rewrite Hmap1; exact Hb_s); try (destruct b_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                  try (rewrite Hmap1; assumption).
          -- (* AQ_CZ_CNOT: second H qa of CZ -> AQ_U1 nil, A_u1 qa nil A_pre_ops *)
             destruct Ha_s as [-> [-> Hqa_lk]].
             destruct (step_unitary_1_amp qs s Alice UH qa _ qs' s' r1 Alice (qstate_dim qs0) HA Hqa_lk Hstep)
               as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, e_st, (A_u1 qa nil A_pre_ops), b_st, (Q_Run (AQ_U1 nil) bq); repeat split; try (qgt_unf_one Hunf Hnr).
             ++ qgt_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UH by (unfold qgt_dim; simpl; lia).
                rewrite Hdim0 in Hamp0; rewrite !Hamp0, !upd_bit_neq by (unfold qgt_wb; simpl; lia).
                assert (Hv0 : forall b0, amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) b0) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                  by (intro b0; apply amp_ext; intros; apply upd_bit_neq; lia).
                assert (HB_inv : forall b0 bqb, B_fac (qstate_dim qs0) AQ_CZ_CNOT bq (g iB) bqb (upd_bit g (qstate_dim qs0) b0) = B_fac (qstate_dim qs0) (AQ_U1 nil) bq (g iB) bqb g).
                { intros b0 bqb; destruct bq; unfold B_fac, qgt_wb; simpl; rewrite ?upd_bit_neq by lia; reflexivity. }
                rewrite !Hv0, !HB_inv; unfold A_fac, qgt_wa; simpl; rewrite !upd_bit_eq.
                destruct (g iA), (g (qstate_dim qs0)); unfold sgn_c; simpl;
                  first [ transitivity (cc * amp (qstate_dim qs0) (qstate_vec qs0) g *
                            (inv_sqrt2 * inv_sqrt2 * (Complex.C1 + Complex.C1) * B_fac (qstate_dim qs0) (AQ_U1 nil) bq (g iB) true g))%C; [lca | rewrite inv_sqrt2_sq; lca]
                        | transitivity (cc * amp (qstate_dim qs0) (qstate_vec qs0) g *
                            (inv_sqrt2 * inv_sqrt2 * (Complex.C1 + Complex.C1) * B_fac (qstate_dim qs0) (AQ_U1 nil) bq (g iB) false g))%C; [lca | rewrite inv_sqrt2_sq; lca]
                        | transitivity (cc * amp (qstate_dim qs0) (qstate_vec qs0) g *
                            (- (inv_sqrt2 * inv_sqrt2 * (Complex.C1 + Complex.C1)) * B_fac (qstate_dim qs0) (AQ_U1 nil) bq (g iB) false g))%C; [lca | rewrite inv_sqrt2_sq; lca] ].
             ++ exists qa, qb, oA, oB, Alice, ob; repeat split; try assumption;
                  try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                  try (exists A_pre_ops; repeat split; try reflexivity; [right; split; [discriminate|reflexivity]|rewrite Hmap1; exact Hqa_lk]);
                  try (rewrite Hmap1; exact Hb_s); try (destruct b_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                  try (rewrite Hmap1; assumption).
          -- (* AQ_U1 done: either measure at A5 qa or step one micro-gate of A_pre_ops *)
             destruct Ha_s as [rem [[[Hrem ->]|[Hrem_ne ->]] [Hops [-> Hqa_lk]]]].
             ++ (* A5 qa: measure qa -> xa *)
                subst rem; rewrite app_nil_r in Hops; subst done; simpl in HA.
                destruct (step_meas_amp qs s Alice qa _ qs' s' r1 Alice (qstate_dim qs0) HA Hqa_lk Hstep)
                  as [xa [rem_d [Hdim_s [Hdim1 [cm [_ [Hcm [Hle [_ [Hmap1 [Hamp1 Hunf]]]]]]]]]]].
                assert (His2 : inv_sqrt2 <> Complex.C0).
                { intro Hz; pose proof inv_sqrt2_sq as Hsq; rewrite Hz, Cmult_0_l in Hsq.
                  apply (f_equal fst) in Hsq; simpl in Hsq; lra. }
                assert (Hshift_lt : forall idx, idx < qstate_dim qs0 -> shift_wire_index (qstate_dim qs0) idx = idx).
                { intros idx Hlt; unfold shift_wire_index; destruct (Nat.ltb_spec (qstate_dim qs0) idx); lia. }
                assert (Hshift_gt : shift_wire_index (qstate_dim qs0) (S (qstate_dim qs0)) = qstate_dim qs0).
                { unfold shift_wire_index; destruct (Nat.ltb_spec (qstate_dim qs0) (S (qstate_dim qs0))); lia. }
                eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
                exists s_st, e_st, (A6 xa), b_st, (Q_Run (AQ_Meas xa) bq); repeat split; try (qgt_unf_one Hunf Hnr).
                ** qgt_none Hstep Hnone.
                ** exists (cm * cc * inv_sqrt2)%C; split; [apply Cmult_neq_0; [apply Cmult_neq_0; assumption|exact His2]|].
                   split; [unfold qgt_dim in *; simpl in *; lia|intro g].
                   pose proof (Hamp1 g) as H1; rewrite !amp_transport_state_vector in H1.
                   rewrite H1, Hamp0.
                   assert (Hv0 : amp (qstate_dim qs0) (qstate_vec qs0) (ins_bit (qstate_dim qs0) xa g) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                     by (apply amp_ext; intros; apply ins_bit_lt; lia).
                   assert (HiA' : ins_bit (qstate_dim qs0) xa g iA = g iA) by (apply ins_bit_lt; lia).
                   assert (HiB' : ins_bit (qstate_dim qs0) xa g iB = g iB) by (apply ins_bit_lt; lia).
                   assert (Hwa' : ins_bit (qstate_dim qs0) xa g (qgt_wa (qstate_dim qs0)) = xa) by (apply ins_bit_eq).
                   assert (HB_inv : forall bqb, B_fac (qstate_dim qs0) (AQ_U1 A_pre_ops) bq (g iB) bqb (ins_bit (qstate_dim qs0) xa g) = B_fac (qstate_dim qs0) (AQ_Meas xa) bq (g iB) bqb g).
                   { intros bqb; destruct bq; unfold B_fac, qgt_wb; simpl; try reflexivity;
                       rewrite ins_bit_gt by lia; simpl; rewrite Nat.sub_0_r; reflexivity. }
                   unfold A_fac; rewrite Hv0, HiA', HiB', Hwa', !HB_inv, !eval_A_pre_ops; lca.
                ** exists qa, qb, oA, oB, Alice, ob.
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I|].
                   split; [split; [left; reflexivity | rewrite Hmap1, remove_and_reindex_lookup_eq; reflexivity]|].
                   split; [|split; [|split]].
                   { (* Hb_s *)
                     destruct bq.
                     - destruct Hb_s as [Hb_c Hqb_lk]; split; [exact Hb_c | rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqb_lk; unfold qgt_wb, shift_qubit_index; simpl; rewrite Hshift_gt; reflexivity].
                     - destruct Hb_s as [-> [-> Hqb_lk]]; repeat split; rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqb_lk; unfold qgt_wb, shift_qubit_index; simpl; rewrite Hshift_gt; reflexivity.
                     - destruct Hb_s as [-> [-> Hqb_lk]]; repeat split; rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqb_lk; unfold qgt_wb, shift_qubit_index; simpl; rewrite Hshift_gt; reflexivity.
                     - destruct Hb_s as [rem_b [Hb_c [Hops_b [-> Hqb_lk]]]]; exists rem_b; repeat split; try assumption; rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqb_lk; unfold qgt_wb, shift_qubit_index; simpl; rewrite Hshift_gt; reflexivity.
                     - destruct Hb_s as [Hb_c Hqb_lk]; split; [exact Hb_c | rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqb_lk; reflexivity].
                     - destruct Hb_s as [rem_b [_ [-> _]]]; simpl in Hcl1; contradiction.
                     - destruct Hb_s as [[->| ->] _]; simpl in Hcl1; contradiction. }
                   { (* Hcl1 /\ Hcl2 *)
                     destruct bq.
                     - destruct Hb_s as [[[-> _]|[[-> _]|[-> _]]] _]; simpl; split; exact Logic.I.
                     - destruct Hb_s as [-> _]; simpl; split; exact Logic.I.
                     - destruct Hb_s as [-> _]; simpl; split; exact Logic.I.
                     - destruct Hb_s as [rem_b [[[_ ->]|[_ ->]] _]]; simpl; split; exact Logic.I.
                     - destruct Hb_s as [[->|[? [->| ->]]] _]; simpl in Hcl1 |- *; try contradiction; split; exact Logic.I.
                     - destruct Hb_s as [rem_b [_ [-> _]]]; simpl in Hcl1; contradiction.
                     - destruct Hb_s as [[->| ->] _]; simpl in Hcl1; contradiction. }
                   { (* qA *)
                     rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite HqA_lk; unfold shift_qubit_index; simpl; rewrite Hshift_lt by lia; reflexivity. }
                   { (* qB and Hspec *)
                     split; [rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite HqB_lk; unfold shift_qubit_index; simpl; rewrite Hshift_lt by lia; reflexivity |].
                     intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite (Hspec r' Hr1 Hr2 Hr3 Hr4).
                     destruct (qstate_map qs0 r') as [[ow idr]|] eqn:H0r; [|reflexivity].
                     unfold shift_qubit_index; simpl; rewrite Hshift_lt by exact (quantum_map_lookup_lt qs0 r' ow idr H0r); reflexivity. }
             ++ (* A_u1 qa done rem: step one micro-gate of A_pre_ops *)
                destruct rem as [|op rem']; [contradiction|].
                assert (Hstep_u : exists (Hdim1 : qstate_dim qs' = qstate_dim qs),
                  qstate_map qs' = qstate_map qs /\
                  (forall g, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g =
                     amp (qstate_dim qs)
                       (uc_eval (match op with
                                 | OpH => @SQIR.H (qstate_dim qs) (qstate_dim qs0)
                                 | OpS => @SQIR.P (qstate_dim qs) (qstate_dim qs0)
                                 | OpT => @SQIR.T (qstate_dim qs) (qstate_dim qs0)
                                 end) × qstate_vec qs) g) /\
                  unfoldM (insert s Alice (proc_A qA (match rem' with nil => A5 qa | _ => A_u1 qa (done ++ op :: nil) rem' end))) s').
                { destruct op; simpl in HA;
                  destruct (step_unitary_1_amp qs s Alice _ qa _ qs' s' r1 Alice (qstate_dim qs0) HA Hqa_lk Hstep)
                    as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]];
                  exists Hdim1; repeat split; try assumption; destruct rem'; exact Hunf. }
                destruct Hstep_u as [Hdim1 [Hmap1 [Hamp1 Hunf]]].
                eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
                exists s_st, e_st, (match rem' with nil => A5 qa | _ => A_u1 qa (done ++ op :: nil) rem' end), b_st, (Q_Run (AQ_U1 (done ++ op :: nil)) bq);
                  repeat split; try (rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr (proc_A_nonrec qA _)); repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption).
                ** qgt_none Hstep Hnone.
                ** exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                   pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0.
                   assert (Hv0 : forall b0, amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) b0) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                     by (intro b0; apply amp_ext; intros; apply upd_bit_neq; lia).
                   assert (HB_inv : forall b0 bqb, B_fac (qstate_dim qs0) (AQ_U1 done) bq (g iB) bqb (upd_bit g (qstate_dim qs0) b0) = B_fac (qstate_dim qs0) (AQ_U1 (done ++ op :: nil)) bq (g iB) bqb g).
                   { intros b0 bqb; destruct bq; unfold B_fac, qgt_wb; simpl; rewrite ?upd_bit_neq by lia; reflexivity. }
                   unfold A_fac, qgt_wa; rewrite !eval_u1_fn_app.
                   rewrite Hdim0 in Hamp0; destruct op; simpl;
                     [rewrite amp_UH by (unfold qgt_dim; simpl; lia); rewrite !Hamp0, !upd_bit_neq by (unfold qgt_wb; simpl; lia); rewrite !Hv0, !HB_inv; unfold A_fac, qgt_wa; simpl; rewrite !upd_bit_eq; lca
                     |rewrite amp_US by (unfold qgt_dim; simpl; lia); rewrite Hamp0; unfold A_fac, B_fac, qgt_wa, qgt_wb; simpl; destruct (g (qstate_dim qs0)); lca
                     |rewrite amp_UT by (unfold qgt_dim; simpl; lia); rewrite Hamp0; unfold A_fac, B_fac, qgt_wa, qgt_wb; simpl; destruct (g (qstate_dim qs0)); lca].
                ** exists qa, qb, oA, oB, Alice, ob; repeat split; try assumption;
                     try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; destruct rem'; exact Logic.I);
                     try (exists rem'; repeat split; [destruct rem'; [left; split; reflexivity|right; split; [discriminate|reflexivity]]|rewrite <- app_assoc; exact Hops|rewrite Hmap1; exact Hqa_lk]);
                     try (rewrite Hmap1; exact Hb_s);
                     try (destruct rem'; exact Hcl1);
                     try exact Hcl2;
                     try (rewrite Hmap1; assumption).
          -- (* AQ_Meas xa: only A8 xa xb can take Tau Alice (IF xb = xa) *)
             destruct Ha_s as [[->|[->|[xb ->]]] Hqa_none]; simpl in HA; try qgt_bad_tau.
             destruct (step_inv_If qs s Alice _ _ _ qs' s' r1 HA Hstep) as [[[Heval Hunf]|[Heval Hunf]] [Hqs' _]];
               subst qs'; simpl in Heval; inversion Heval as [Heqb];
               replace (Bool.eqb xb xa) with (Bool.eqb xa xb) in Heqb by (destruct xa, xb; reflexivity).
             { eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
               exists s_st, e_st, (A9 xa xb nil (if Bool.eqb xa xb then Sdag_ops else S_ops)), b_st, (Q_Run (AQ_SU1 xa xb nil) bq);
                 repeat split; try (rewrite ?Heqb; qgt_unf_one Hunf Hnr).
               - qgt_none Hstep Hnone.
               - exists cc; split; [exact Hcc|split; [exact Hdim0|intro g; rewrite Hamp0; unfold A_fac, B_fac, qgt_wb; simpl; lca]].
               - exists qa, qb, oA, oB, oa, ob; repeat split; try assumption;
                   try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                   try (exists (if Bool.eqb xa xb then Sdag_ops else S_ops); repeat split; try (destruct (Bool.eqb xa xb); discriminate); reflexivity || exact Hqa_none).
                 destruct bq; try exact Logic.I;
                   [ destruct Hb_s as [[->|[xa' [->| ->]]] _]; simpl in Hcl1; try contradiction; destruct Hcl1 as [_ ->]; reflexivity
                   | destruct Hb_s as [rem_b [_ [-> _]]]; simpl in Hcl1; destruct Hcl1 as [-> ->]; split; reflexivity
                   | destruct Hb_s as [[->| ->] _]; simpl in Hcl1; destruct Hcl1 as [-> ->]; split; reflexivity ]. }
             { eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
               exists s_st, e_st, (A9 xa xb nil (if Bool.eqb xa xb then Sdag_ops else S_ops)), b_st, (Q_Run (AQ_SU1 xa xb nil) bq);
                 repeat split; try (rewrite ?Heqb; qgt_unf_one Hunf Hnr).
               - qgt_none Hstep Hnone.
               - exists cc; split; [exact Hcc|split; [exact Hdim0|intro g; rewrite Hamp0; unfold A_fac, B_fac, qgt_wb; simpl; lca]].
               - exists qa, qb, oA, oB, oa, ob; repeat split; try assumption;
                   try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                   try (exists (if Bool.eqb xa xb then Sdag_ops else S_ops); repeat split; try (destruct (Bool.eqb xa xb); discriminate); reflexivity || exact Hqa_none).
                 destruct bq; try exact Logic.I;
                   [ destruct Hb_s as [[->|[xa' [->| ->]]] _]; simpl in Hcl1; try contradiction; destruct Hcl1 as [_ ->]; reflexivity
                   | destruct Hb_s as [rem_b [_ [-> _]]]; simpl in Hcl1; destruct Hcl1 as [-> ->]; split; reflexivity
                   | destruct Hb_s as [[->| ->] _]; simpl in Hcl1; destruct Hcl1 as [-> ->]; split; reflexivity ]. }
          -- (* AQ_SU1 xa xb done *)
             destruct Ha_s as [rem [Hrem_ne [-> [Hops Hqa_none]]]].
             destruct rem as [|op rem']; [contradiction|].
             assert (Hop_S : op = OpS) by (destruct (Bool.eqb xa xb); destruct done as [|o1 [|o2 [|o3 tl]]]; simpl in Hops; inversion Hops; try reflexivity; exfalso; destruct tl; discriminate).
             subst op; simpl in HA.
             assert (HoA : oA = Alice) by (destruct e_st; simpl in Henv; intuition (discriminate || contradiction)); subst oA.
             destruct (step_unitary_1_amp qs s Alice US qA _ qs' s' r1 Alice iA HA HqA_lk Hstep)
               as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
             assert (Hamp_step : forall g, amp (qgt_dim (qstate_dim qs0) (AQ_SU1 xa xb (done ++ OpS :: nil)) bq) (transport_state_vector (eq_trans Hdim1 Hdim0) (qstate_vec qs')) g =
               (cc * amp (qstate_dim qs0) (qstate_vec qs0) g *
                (A_fac (qstate_dim qs0) (AQ_SU1 xa xb (done ++ OpS :: nil)) (g iA) false g * B_fac (qstate_dim qs0) (AQ_SU1 xa xb (done ++ OpS :: nil)) bq (g iB) true g +
                 A_fac (qstate_dim qs0) (AQ_SU1 xa xb (done ++ OpS :: nil)) (g iA) true g * B_fac (qstate_dim qs0) (AQ_SU1 xa xb (done ++ OpS :: nil)) bq (g iB) false g))%C).
             { intro g; rewrite amp_transport_state_vector; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1.
               rewrite H1, Hdim0, amp_US by (unfold qgt_dim; simpl; lia); rewrite Hdim0 in Hamp0; rewrite Hamp0; unfold A_fac, B_fac, qgt_wb; rewrite eval_u1_fn_app; simpl; lca. }
             destruct rem' as [|op2 rem2].
             ++ try rewrite app_nil_r in Hops.
                eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
                exists s_st, e_st, A10, b_st, (Q_Run (AQ_Done xa xb) bq); repeat split; try (qgt_unf_one Hunf Hnr).
                ** qgt_none Hstep Hnone.
                ** exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                   pose proof (Hamp_step g) as Hs1; rewrite amp_transport_state_vector in Hs1; rewrite Hs1.
                   unfold A_fac, B_fac, qgt_wb; rewrite Hops; unfold A_final_val, Sdag_ops, S_ops; destruct (Bool.eqb xa xb), (g iA); simpl; lca.
                ** exists qa, qb, Alice, oB, oa, ob; repeat split; try assumption;
                     try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                     try (left; reflexivity);
                     try (rewrite Hmap1; exact Hqa_none);
                     try (rewrite Hmap1; exact Hb_s); try (destruct b_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                     try (rewrite Hmap1; assumption).
             ++ eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
                exists s_st, e_st, (A9 xa xb (done ++ OpS :: nil) (op2 :: rem2)), b_st, (Q_Run (AQ_SU1 xa xb (done ++ OpS :: nil)) bq); repeat split; try (qgt_unf_one Hunf Hnr).
                ** qgt_none Hstep Hnone.
                ** exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                   pose proof (Hamp_step g) as Hs1; rewrite amp_transport_state_vector in Hs1; exact Hs1.
                ** exists qa, qb, Alice, oB, oa, ob; repeat split; try assumption;
                     try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                     try (exists (op2 :: rem2); repeat split; [discriminate|rewrite <- app_assoc; exact Hops|rewrite Hmap1; exact Hqa_none]);
                     try (rewrite Hmap1; exact Hb_s); try (destruct b_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                     try (rewrite Hmap1; assumption).
          -- (* AQ_Done: only sends qA -> Env *)
             destruct Ha_s as [[->| ->] _]; simpl in HA; qgt_bad_tau.
        * (* Tau Bob: mirror of Alice *)
          destruct bq as [| | |done|xb|xa xb done|xa xb].
          -- (* BQ_Pre *)
             destruct Hb_s as [[[-> _]|[[-> _]|[-> ->]]] Hqb_lk]; simpl in HB; try qgt_bad_tau.
             set (wb := qgt_wb (qstate_dim qs0) aq).
             destruct (step_unitary_1_amp qs s Bob UH qb _ qs' s' r1 Bob wb HB Hqb_lk Hstep)
               as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, e_st, a_st, (B3 qb), (Q_Run aq BQ_CZ_H1); repeat split; try (qgt_unf_one Hunf Hnr).
             ++ qgt_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UH by (unfold wb, qgt_wb, qgt_dim; destruct aq; simpl; lia).
                rewrite Hdim0 in Hamp0; rewrite !Hamp0, !upd_bit_neq by (unfold wb, qgt_wb; destruct aq; simpl; lia).
                assert (Hv0 : forall b0, amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g wb b0) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                  by (intro b0; apply amp_ext; intros; apply upd_bit_neq; unfold wb, qgt_wb; destruct aq; simpl; lia).
                assert (HA_inv : forall b0 bqa, A_fac (qstate_dim qs0) aq (g iA) bqa (upd_bit g wb b0) = A_fac (qstate_dim qs0) aq (g iA) bqa g).
                { intros b0 bqa; destruct aq; unfold A_fac, qgt_wa, wb, qgt_wb; simpl; rewrite ?upd_bit_neq by lia; reflexivity. }
                rewrite !Hv0, !HA_inv; unfold B_fac; fold wb; simpl; rewrite !upd_bit_eq; lca.
             ++ exists qa, qb, oA, oB, oa, Bob; repeat split; try assumption;
                  try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                  try (rewrite Hmap1; exact Ha_s); try (destruct a_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                  try (rewrite Hmap1; assumption).
          -- (* BQ_CZ_H1 *)
             destruct Hb_s as [-> [-> Hqb_lk]].
             set (wb := qgt_wb (qstate_dim qs0) aq).
             assert (HoB : oB = Bob) by (destruct e_st; simpl in Henv; intuition (discriminate || contradiction)); subst oB.
             destruct (step_unitary_2_amp qs s Bob UCNOT qB qb _ qs' s' r1 Bob iB Bob wb HB HqB_lk Hqb_lk Hstep)
               as [Hdim1 [_ [_ [_ [_ [Hmap1 [Hamp1 [Hunf _]]]]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, e_st, a_st, (B4 qb), (Q_Run aq BQ_CZ_CNOT); repeat split; try (qgt_unf_one Hunf Hnr).
             ++ qgt_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UCNOT by (unfold wb, qgt_wb, qgt_dim; destruct aq; simpl; lia).
                rewrite Hdim0 in Hamp0. destruct (g iB) eqn:EgiB.
                ** rewrite Hamp0.
                   assert (Hv0 : amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g wb (negb (g wb))) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                     by (apply amp_ext; intros; apply upd_bit_neq; unfold wb, qgt_wb; destruct aq; simpl; lia).
                   assert (HA_inv : forall bqa, A_fac (qstate_dim qs0) aq (g iA) bqa (upd_bit g wb (negb (g wb))) = A_fac (qstate_dim qs0) aq (g iA) bqa g).
                   { intro bqa; destruct aq; unfold A_fac, qgt_wa, wb, qgt_wb; simpl; rewrite ?upd_bit_neq by lia; reflexivity. }
                   rewrite !upd_bit_neq by (unfold wb, qgt_wb; destruct aq; simpl; lia); rewrite Hv0, !HA_inv; unfold B_fac; fold wb; simpl; rewrite upd_bit_eq; rewrite ?EgiB; destruct (g wb); simpl; lca.
                ** rewrite Hamp0; unfold B_fac; fold wb; simpl; rewrite ?EgiB; destruct (g wb); simpl; lca.
             ++ exists qa, qb, oA, Bob, oa, Bob; repeat split; try assumption;
                  try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                  try (rewrite Hmap1; exact Ha_s); try (destruct a_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                  try (rewrite Hmap1; assumption).
          -- (* BQ_CZ_CNOT: second H qb of CZ -> BQ_U1 nil *)
             destruct Hb_s as [-> [-> Hqb_lk]].
             set (wb := qgt_wb (qstate_dim qs0) aq).
             destruct (step_unitary_1_amp qs s Bob UH qb _ qs' s' r1 Bob wb HB Hqb_lk Hstep)
               as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, e_st, a_st, (B_u1 qb nil B_pre_ops), (Q_Run aq (BQ_U1 nil)); repeat split; try (qgt_unf_one Hunf Hnr).
             ++ qgt_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UH by (unfold wb, qgt_wb, qgt_dim; destruct aq; simpl; lia).
                rewrite Hdim0 in Hamp0; rewrite !Hamp0, !upd_bit_neq by (unfold wb, qgt_wb; destruct aq; simpl; lia).
                assert (Hv0 : forall b0, amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g wb b0) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                  by (intro b0; apply amp_ext; intros; apply upd_bit_neq; unfold wb, qgt_wb; destruct aq; simpl; lia).
                assert (HA_inv : forall b0 bqa, A_fac (qstate_dim qs0) aq (g iA) bqa (upd_bit g wb b0) = A_fac (qstate_dim qs0) aq (g iA) bqa g).
                { intros b0 bqa; destruct aq; unfold A_fac, qgt_wa, wb, qgt_wb; simpl; rewrite ?upd_bit_neq by lia; reflexivity. }
                rewrite !Hv0, !HA_inv; unfold B_fac; fold wb; simpl; rewrite !upd_bit_eq.
                destruct (g iB), (g wb); unfold sgn_c; simpl;
                  first [ transitivity (cc * amp (qstate_dim qs0) (qstate_vec qs0) g *
                            (inv_sqrt2 * inv_sqrt2 * (Complex.C1 + Complex.C1) * A_fac (qstate_dim qs0) aq (g iA) true g))%C; [lca | rewrite inv_sqrt2_sq; lca]
                        | transitivity (cc * amp (qstate_dim qs0) (qstate_vec qs0) g *
                            (inv_sqrt2 * inv_sqrt2 * (Complex.C1 + Complex.C1) * A_fac (qstate_dim qs0) aq (g iA) false g))%C; [lca | rewrite inv_sqrt2_sq; lca]
                        | transitivity (cc * amp (qstate_dim qs0) (qstate_vec qs0) g *
                            (- (inv_sqrt2 * inv_sqrt2 * (Complex.C1 + Complex.C1)) * A_fac (qstate_dim qs0) aq (g iA) false g))%C; [lca | rewrite inv_sqrt2_sq; lca] ].
             ++ exists qa, qb, oA, oB, oa, Bob; repeat split; try assumption;
                  try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                  try (rewrite Hmap1; exact Ha_s); try (destruct a_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                  try (exists B_pre_ops; repeat split; try reflexivity; [right; split; [discriminate|reflexivity]|rewrite Hmap1; exact Hqb_lk]);
                  try (rewrite Hmap1; assumption).
          -- (* BQ_U1 done: either measure at B5 qb or step one micro-gate of B_pre_ops *)
             destruct Hb_s as [rem [[[Hrem ->]|[Hrem_ne ->]] [Hops [-> Hqb_lk]]]].
             ++ (* B5 qb: measure qb -> xb *)
                subst rem; rewrite app_nil_r in Hops; subst done; simpl in HB.
                set (wb := qgt_wb (qstate_dim qs0) aq).
                destruct (step_meas_amp qs s Bob qb _ qs' s' r1 Bob wb HB Hqb_lk Hstep)
                  as [xb [rem_d [Hdim_s [Hdim1 [cm [_ [Hcm [Hle [_ [Hmap1 [Hamp1 Hunf]]]]]]]]]]].
                assert (His2 : inv_sqrt2 <> Complex.C0).
                { intro Hz; pose proof inv_sqrt2_sq as Hsq; rewrite Hz, Cmult_0_l in Hsq.
                  apply (f_equal fst) in Hsq; simpl in Hsq; lra. }
                assert (Hshift_lt : forall idx, idx < wb -> shift_wire_index wb idx = idx).
                { intros idx Hlt; unfold shift_wire_index; destruct (Nat.ltb_spec wb idx); lia. }
                eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
                exists s_st, e_st, a_st, (B6 xb), (Q_Run aq (BQ_Meas xb)); repeat split; try (qgt_unf_one Hunf Hnr).
                ** qgt_none Hstep Hnone.
                ** exists (cm * cc * inv_sqrt2)%C; split; [apply Cmult_neq_0; [apply Cmult_neq_0; assumption|exact His2]|].
                   split; [unfold qgt_dim in *; simpl in *; lia|intro g].
                   pose proof (Hamp1 g) as H1; rewrite !amp_transport_state_vector in H1.
                   rewrite H1, Hamp0.
                   assert (Hv0 : amp (qstate_dim qs0) (qstate_vec qs0) (ins_bit wb xb g) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                     by (apply amp_ext; intros; apply ins_bit_lt; unfold wb, qgt_wb; destruct aq; simpl; lia).
                   assert (HiA' : ins_bit wb xb g iA = g iA) by (apply ins_bit_lt; unfold wb, qgt_wb; destruct aq; simpl; lia).
                   assert (HiB' : ins_bit wb xb g iB = g iB) by (apply ins_bit_lt; unfold wb, qgt_wb; destruct aq; simpl; lia).
                   assert (Hwb' : ins_bit wb xb g wb = xb) by (apply ins_bit_eq).
                   assert (HA_inv : forall bqa, A_fac (qstate_dim qs0) aq (g iA) bqa (ins_bit wb xb g) = A_fac (qstate_dim qs0) aq (g iA) bqa g).
                   { intros bqa; destruct aq; unfold A_fac, qgt_wa, wb, qgt_wb; simpl; try reflexivity;
                       rewrite ins_bit_lt by lia; reflexivity. }
                   unfold B_fac; fold wb; rewrite Hv0, HiA', HiB', Hwb', !HA_inv, !eval_B_pre_ops; lca.
                ** exists qa, qb, oA, oB, oa, Bob.
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [assumption|].
                   split; [destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I|].
                   split; [|split; [split; [left; reflexivity | rewrite Hmap1, remove_and_reindex_lookup_eq; reflexivity]|split; [|split]]].
                   { (* Ha_s *)
                     destruct aq.
                     - destruct Ha_s as [Ha_c Hqa_lk]; split; [exact Ha_c | rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqa_lk; unfold qgt_wa, wb, qgt_wb, shift_qubit_index; simpl; rewrite Hshift_lt by (unfold wb, qgt_wb; simpl; lia); reflexivity].
                     - destruct Ha_s as [-> [-> Hqa_lk]]; repeat split; rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqa_lk; unfold qgt_wa, wb, qgt_wb, shift_qubit_index; simpl; rewrite Hshift_lt by (unfold wb, qgt_wb; simpl; lia); reflexivity.
                     - destruct Ha_s as [-> [-> Hqa_lk]]; repeat split; rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqa_lk; unfold qgt_wa, wb, qgt_wb, shift_qubit_index; simpl; rewrite Hshift_lt by (unfold wb, qgt_wb; simpl; lia); reflexivity.
                     - destruct Ha_s as [rem_a [Ha_c [Hops_a [-> Hqa_lk]]]]; exists rem_a; repeat split; try assumption; rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqa_lk; unfold qgt_wa, wb, qgt_wb, shift_qubit_index; simpl; rewrite Hshift_lt by (unfold wb, qgt_wb; simpl; lia); reflexivity.
                     - destruct Ha_s as [Ha_c Hqa_lk]; split; [exact Ha_c | rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite Hqa_lk; reflexivity].
                     - destruct Ha_s as [rem_a [_ [-> _]]]; simpl in Hcl1; contradiction.
                     - destruct Ha_s as [[->| ->] _]; simpl in Hcl1; contradiction. }
                   { (* Hcl1 /\ Hcl2 *)
                     destruct aq.
                     - destruct Ha_s as [[[-> _]|[[-> _]|[-> _]]] _]; simpl; split; exact Logic.I.
                     - destruct Ha_s as [-> _]; simpl; split; exact Logic.I.
                     - destruct Ha_s as [-> _]; simpl; split; exact Logic.I.
                     - destruct Ha_s as [rem_a [[[_ ->]|[_ ->]] _]]; simpl; split; exact Logic.I.
                     - destruct Ha_s as [[->|[->|[? ->]]] _]; simpl in Hcl1 |- *; try contradiction; split; exact Logic.I.
                     - destruct Ha_s as [rem_a [_ [-> _]]]; simpl in Hcl1; contradiction.
                     - destruct Ha_s as [[->| ->] _]; simpl in Hcl1; contradiction. }
                   { (* qA *)
                     rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite HqA_lk; unfold shift_qubit_index; simpl; rewrite Hshift_lt by (unfold wb, qgt_wb; destruct aq; simpl; lia); reflexivity. }
                   { (* qB and Hspec *)
                     split; [rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite HqB_lk; unfold shift_qubit_index; simpl; rewrite Hshift_lt by (unfold wb, qgt_wb; destruct aq; simpl; lia); reflexivity |].
                     intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap1, remove_and_reindex_lookup_neq by congruence; rewrite (Hspec r' Hr1 Hr2 Hr3 Hr4).
                     destruct (qstate_map qs0 r') as [[ow idr]|] eqn:H0r; [|reflexivity].
                     pose proof (quantum_map_lookup_lt qs0 r' ow idr H0r) as Hidr; unfold shift_qubit_index; simpl; rewrite Hshift_lt by ltac:(unfold wb, qgt_wb; destruct aq; simpl; lia); reflexivity. }
             ++ (* B_u1 qb done rem *)
                destruct rem as [|op rem']; [contradiction|].
                set (wb := qgt_wb (qstate_dim qs0) aq).
                assert (Hstep_u : exists (Hdim1 : qstate_dim qs' = qstate_dim qs),
                  qstate_map qs' = qstate_map qs /\
                  (forall g, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g =
                     amp (qstate_dim qs)
                       (uc_eval (match op with
                                 | OpH => @SQIR.H (qstate_dim qs) wb
                                 | OpS => @SQIR.P (qstate_dim qs) wb
                                 | OpT => @SQIR.T (qstate_dim qs) wb
                                 end) × qstate_vec qs) g) /\
                  unfoldM (insert s Bob (proc_B qB (match rem' with nil => B5 qb | _ => B_u1 qb (done ++ op :: nil) rem' end))) s').
                { destruct op; simpl in HB;
                  destruct (step_unitary_1_amp qs s Bob _ qb _ qs' s' r1 Bob wb HB Hqb_lk Hstep)
                    as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]];
                  exists Hdim1; repeat split; try assumption; destruct rem'; exact Hunf. }
                destruct Hstep_u as [Hdim1 [Hmap1 [Hamp1 Hunf]]].
                eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
                exists s_st, e_st, a_st, (match rem' with nil => B5 qb | _ => B_u1 qb (done ++ op :: nil) rem' end), (Q_Run aq (BQ_U1 (done ++ op :: nil)));
                  repeat split; try (rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr (proc_B_nonrec qB _)); repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption).
                ** qgt_none Hstep Hnone.
                ** exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                   pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0.
                   assert (Hv0 : forall b0, amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g wb b0) = amp (qstate_dim qs0) (qstate_vec qs0) g)
                     by (intro b0; apply amp_ext; intros; apply upd_bit_neq; unfold wb, qgt_wb; destruct aq; simpl; lia).
                   assert (HA_inv : forall b0 bqa, A_fac (qstate_dim qs0) aq (g iA) bqa (upd_bit g wb b0) = A_fac (qstate_dim qs0) aq (g iA) bqa g).
                   { intros b0 bqa; destruct aq; unfold A_fac, qgt_wa, wb, qgt_wb; simpl; rewrite ?upd_bit_neq by lia; reflexivity. }
                   unfold B_fac; fold wb; rewrite !eval_u1_fn_app.
                   rewrite Hdim0 in Hamp0; destruct op; simpl;
                     [rewrite amp_UH by (unfold wb, qgt_wb, qgt_dim; destruct aq; simpl; lia); rewrite !Hamp0, !upd_bit_neq by (unfold wb, qgt_wb; destruct aq; simpl; lia); rewrite !Hv0, !HA_inv; unfold B_fac; fold wb; simpl; rewrite !upd_bit_eq; lca
                     |rewrite amp_US by (unfold wb, qgt_wb, qgt_dim; destruct aq; simpl; lia); rewrite Hamp0; unfold B_fac; fold wb; simpl; destruct (g wb); lca
                     |rewrite amp_UT by (unfold wb, qgt_wb, qgt_dim; destruct aq; simpl; lia); rewrite Hamp0; unfold B_fac; fold wb; simpl; destruct (g wb); lca].
                ** exists qa, qb, oA, oB, oa, Bob; repeat split; try assumption;
                     try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; destruct rem'; exact Logic.I);
                     try (rewrite Hmap1; exact Ha_s);
                     try (exists rem'; repeat split; try reflexivity; [destruct rem'; [left; split; reflexivity|right; split; [discriminate|reflexivity]]|rewrite <- app_assoc; exact Hops|rewrite Hmap1; exact Hqb_lk]);
                     try (destruct rem'; exact Hcl1);
                     try exact Hcl2;
                     try (rewrite Hmap1; assumption).
          -- (* BQ_Meas xb: only B8 xa xb can take Tau Bob (IF xa = xb) *)
             destruct Hb_s as [[->|[xa [->| ->]]] Hqb_none]; simpl in HB; try qgt_bad_tau.
             destruct (step_inv_If qs s Bob _ _ _ qs' s' r1 HB Hstep) as [[[Heval Hunf]|[Heval Hunf]] [Hqs' _]];
               subst qs'; simpl in Heval; inversion Heval as [Heqb].
             { eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
               exists s_st, e_st, a_st, (B9 xa xb nil (if Bool.eqb xa xb then S_ops else Sdag_ops)), (Q_Run aq (BQ_SU1 xa xb nil));
                 repeat split; try (rewrite ?Heqb; qgt_unf_one Hunf Hnr).
               - qgt_none Hstep Hnone.
               - exists cc; split; [exact Hcc|split; [exact Hdim0|intro g; rewrite Hamp0; unfold B_fac; simpl; lca]].
               - exists qa, qb, oA, oB, oa, ob; repeat split; try assumption;
                   try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                   try (exists (if Bool.eqb xa xb then S_ops else Sdag_ops); repeat split; try (destruct (Bool.eqb xa xb); discriminate); reflexivity || exact Hqb_none).
                 destruct aq; try exact Logic.I;
                   [ destruct Ha_s as [[->|[->|[xb' ->]]] _]; simpl in Hcl1; try contradiction; destruct Hcl1 as [-> _]; reflexivity
                   | destruct Ha_s as [rem_a [_ [-> _]]]; simpl in Hcl1; destruct Hcl1 as [-> ->]; split; reflexivity
                   | destruct Ha_s as [[->| ->] _]; simpl in Hcl1; destruct Hcl1 as [-> ->]; split; reflexivity ]. }
             { eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
               exists s_st, e_st, a_st, (B9 xa xb nil (if Bool.eqb xa xb then S_ops else Sdag_ops)), (Q_Run aq (BQ_SU1 xa xb nil));
                 repeat split; try (rewrite ?Heqb; qgt_unf_one Hunf Hnr).
               - qgt_none Hstep Hnone.
               - exists cc; split; [exact Hcc|split; [exact Hdim0|intro g; rewrite Hamp0; unfold B_fac; simpl; lca]].
               - exists qa, qb, oA, oB, oa, ob; repeat split; try assumption;
                   try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                   try (exists (if Bool.eqb xa xb then S_ops else Sdag_ops); repeat split; try (destruct (Bool.eqb xa xb); discriminate); reflexivity || exact Hqb_none).
                 destruct aq; try exact Logic.I;
                   [ destruct Ha_s as [[->|[->|[xb' ->]]] _]; simpl in Hcl1; try contradiction; destruct Hcl1 as [-> _]; reflexivity
                   | destruct Ha_s as [rem_a [_ [-> _]]]; simpl in Hcl1; destruct Hcl1 as [-> ->]; split; reflexivity
                   | destruct Ha_s as [[->| ->] _]; simpl in Hcl1; destruct Hcl1 as [-> ->]; split; reflexivity ]. }
          -- (* BQ_SU1 *)
             destruct Hb_s as [rem [Hrem_ne [-> [Hops Hqb_none]]]].
             destruct rem as [|op rem']; [contradiction|].
             assert (Hop_S : op = OpS) by (destruct (Bool.eqb xa xb); destruct done as [|o1 [|o2 [|o3 tl]]]; simpl in Hops; inversion Hops; try reflexivity; exfalso; destruct tl; discriminate).
             subst op; simpl in HB.
             assert (HoB : oB = Bob) by (destruct e_st; simpl in Henv; intuition (discriminate || contradiction)); subst oB.
             destruct (step_unitary_1_amp qs s Bob US qB _ qs' s' r1 Bob iB HB HqB_lk Hstep)
               as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
             assert (Hamp_step : forall g, amp (qgt_dim (qstate_dim qs0) aq (BQ_SU1 xa xb (done ++ OpS :: nil))) (transport_state_vector (eq_trans Hdim1 Hdim0) (qstate_vec qs')) g =
               (cc * amp (qstate_dim qs0) (qstate_vec qs0) g *
                (A_fac (qstate_dim qs0) aq (g iA) false g * B_fac (qstate_dim qs0) aq (BQ_SU1 xa xb (done ++ OpS :: nil)) (g iB) true g +
                 A_fac (qstate_dim qs0) aq (g iA) true g * B_fac (qstate_dim qs0) aq (BQ_SU1 xa xb (done ++ OpS :: nil)) (g iB) false g))%C).
             { intro g; rewrite amp_transport_state_vector; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1.
               rewrite H1, Hdim0, amp_US by (unfold qgt_dim; destruct aq; simpl; lia); rewrite Hdim0 in Hamp0; rewrite Hamp0; unfold B_fac; rewrite eval_u1_fn_app; simpl; lca. }
             destruct rem' as [|op2 rem2].
             ++ try rewrite app_nil_r in Hops.
                eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
                exists s_st, e_st, a_st, B10, (Q_Run aq (BQ_Done xa xb)); repeat split; try (qgt_unf_one Hunf Hnr).
                ** qgt_none Hstep Hnone.
                ** exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                   pose proof (Hamp_step g) as Hs1; rewrite amp_transport_state_vector in Hs1; rewrite Hs1.
                   unfold B_fac; rewrite Hops; unfold B_final_val, Sdag_ops, S_ops; destruct (Bool.eqb xa xb), (g iB); simpl; lca.
                ** exists qa, qb, oA, Bob, oa, ob; repeat split; try assumption;
                     try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                     try (rewrite Hmap1; exact Ha_s); try (destruct a_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                     try (left; reflexivity);
                     try (rewrite Hmap1; exact Hqb_none);
                     try (rewrite Hmap1; assumption).
             ++ eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
                exists s_st, e_st, a_st, (B9 xa xb (done ++ OpS :: nil) (op2 :: rem2)), (Q_Run aq (BQ_SU1 xa xb (done ++ OpS :: nil))); repeat split; try (qgt_unf_one Hunf Hnr).
                ** qgt_none Hstep Hnone.
                ** exists cc; split; [exact Hcc|split; [unfold qgt_dim in *; simpl in *; lia|intro g]].
                   pose proof (Hamp_step g) as Hs1; rewrite amp_transport_state_vector in Hs1; exact Hs1.
                ** exists qa, qb, oA, Bob, oa, ob; repeat split; try assumption;
                     try (destruct e_st; simpl in Henv; repeat match goal with H : _ /\ _ |- _ => destruct H end; try contradiction; try discriminate; repeat split; try assumption; try reflexivity; exact Logic.I);
                     try (rewrite Hmap1; exact Ha_s); try (destruct a_st; try exact Logic.I; exact Hcl1); try exact Hcl1; try exact Hcl2;
                     try (exists (op2 :: rem2); repeat split; try reflexivity; [discriminate|rewrite <- app_assoc; exact Hops|rewrite Hmap1; exact Hqb_none]);
                     try (rewrite Hmap1; assumption).
          -- (* BQ_Done *)
             destruct Hb_s as [[->| ->] _]; simpl in HB; qgt_bad_tau.
      + (* Transmit in Q_Run: handled symmetrically *)
        Ltac qgt_pres_Ha aq Hneq1 Ha_s :=
          let Hc := fresh "Hc" in let Hlkq := fresh "Hlkq" in
          let H1 := fresh "H1" in let H2 := fresh "H2" in let H3 := fresh "H3" in let rem := fresh "rem" in
          destruct aq;
          [ destruct Ha_s as [Hc Hlkq]; repeat split; try assumption; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Ha_s as [H1 [H2 Hlkq]]; repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Ha_s as [H1 [H2 Hlkq]]; repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Ha_s as [rem [H1 [H2 [H3 Hlkq]]]]; exists rem; repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Ha_s as [Hc Hlkq]; repeat split; try assumption; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Ha_s as [rem [H1 [H2 [H3 Hlkq]]]]; exists rem; repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Ha_s as [Hc Hlkq]; repeat split; try assumption; rewrite Hneq1 by congruence; exact Hlkq ].
        Ltac qgt_pres_Hb bq Hneq1 Hb_s :=
          let Hc := fresh "Hc" in let Hlkq := fresh "Hlkq" in
          let H1 := fresh "H1" in let H2 := fresh "H2" in let H3 := fresh "H3" in let rem := fresh "rem" in
          destruct bq;
          [ destruct Hb_s as [Hc Hlkq]; repeat split; try assumption; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Hb_s as [H1 [H2 Hlkq]]; repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Hb_s as [H1 [H2 Hlkq]]; repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Hb_s as [rem [H1 [H2 [H3 Hlkq]]]]; exists rem; repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Hb_s as [Hc Hlkq]; repeat split; try assumption; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Hb_s as [rem [H1 [H2 [H3 Hlkq]]]]; exists rem; repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hlkq
          | destruct Hb_s as [Hc Hlkq]; repeat split; try assumption; rewrite Hneq1 by congruence; exact Hlkq ].
        Ltac qgt_pres_env e_st Henv :=
          destruct e_st; simpl in Henv |- *;
          repeat match goal with H : _ /\ _ |- _ => destruct H end;
          try contradiction; try discriminate;
          repeat split; try assumption; try reflexivity; exact Logic.I.
        destruct Hact as [[->|[->|[->| ->]]] [->|[->|[->| ->]]]];
          try solve [
            let dp p := match p with
              | Source => try (destruct Hsrc as [[-> _]|[[-> _]|[-> _]]])
              | Env => try (destruct e_st)
              | Alice => try (destruct aq;
                  [destruct Ha_s as [[[-> _]|[[-> _]|[-> _]]] _]
                  |destruct Ha_s as [-> _]
                  |destruct Ha_s as [-> _]
                  |destruct Ha_s as [rem [[[_ ->]|[_ ->]] _]]; try (destruct rem as [|[]])
                  |destruct Ha_s as [[->|[->|[? ->]]] _]
                  |destruct Ha_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r]
                  |destruct Ha_s as [[->| ->] _]])
              | Bob => try (destruct bq;
                  [destruct Hb_s as [[[-> _]|[[-> _]|[-> _]]] _]
                  |destruct Hb_s as [-> _]
                  |destruct Hb_s as [-> _]
                  |destruct Hb_s as [rem [[[_ ->]|[_ ->]] _]]; try (destruct rem as [|[]])
                  |destruct Hb_s as [[->|[? [->| ->]]] _]
                  |destruct Hb_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r]
                  |destruct Hb_s as [[->| ->] _]])
              end in
            match goal with
            | H : step (_, _) (Transmit ?p1 ?p2 _ _) _ _ |- _ =>
                dp p1; dp p2; simpl in HS, HE, HA, HB; qgt_bad_tx Hnr
            end].
        * (* Source -> Alice (qa) *)
          destruct Hsrc as [[-> [-> ->]]|[[-> _]|[-> _]]]; simpl in HS; try qgt_bad_tx Hnr.
          destruct aq;
            [ destruct Ha_s as [[[-> _]|[[-> _]|[-> _]]] Hqa_lk]
            | destruct Ha_s as [-> _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [-> _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [rem [[[_ ->]|[_ ->]] _]]; simpl in HA; try (destruct rem as [|[]]; simpl in HA); qgt_bad_tx Hnr
            | destruct Ha_s as [[->|[->|[? ->]]] _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r; simpl in HA; qgt_bad_tx Hnr]
            | destruct Ha_s as [[->| ->] _]; simpl in HA; qgt_bad_tx Hnr ]; simpl in HA; try qgt_bad_tx Hnr.
          destruct (step_comm_Q_val qs s Source Alice l QGT.l_a_in v qa qs' s' r1 _ _ HS HA Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hqa' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite Hqa_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S6 qa qb), e_st, (A2 qa), b_st, (Q_Run AQ_Pre bq); repeat split; try (qgt_unf_two Source Alice Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists qa, qb, oA, oB, Alice, Source; repeat split; try assumption.
             ++ right; left; auto.
             ++ qgt_pres_env e_st Henv.
             ++ right; right; auto.
             ++ qgt_pres_Hb bq Hneq1 Hb_s.
             ++ rewrite Hneq1 by congruence; exact HqA_lk.
             ++ rewrite Hneq1 by congruence; exact HqB_lk.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Source -> Bob (qb) *)
          destruct Hsrc as [[-> _]|[[-> [-> ->]]|[-> _]]]; simpl in HS; try qgt_bad_tx Hnr.
          destruct bq;
            [ destruct Hb_s as [[[-> _]|[[-> _]|[-> _]]] Hqb_lk]
            | destruct Hb_s as [-> _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [-> _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [rem [[[_ ->]|[_ ->]] _]]; simpl in HB; try (destruct rem as [|[]]; simpl in HB); qgt_bad_tx Hnr
            | destruct Hb_s as [[->|[? [->| ->]]] _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r; simpl in HB; qgt_bad_tx Hnr]
            | destruct Hb_s as [[->| ->] _]; simpl in HB; qgt_bad_tx Hnr ]; simpl in HB; try qgt_bad_tx Hnr.
          destruct (step_comm_Q_val qs s Source Bob l QGT.l_b_in v qb qs' s' r1 _ _ HS HB Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hqb' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite Hqb_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists S7, e_st, a_st, (B2 qb), (Q_Run aq BQ_Pre); repeat split; try (qgt_unf_two Source Bob Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists qa, qb, oA, oB, Alice, Bob; repeat split; try assumption.
             ++ right; right; auto.
             ++ qgt_pres_env e_st Henv.
             ++ qgt_pres_Ha aq Hneq1 Ha_s.
             ++ right; right; auto.
             ++ rewrite Hneq1 by congruence; exact HqA_lk.
             ++ rewrite Hneq1 by congruence; exact HqB_lk.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Env -> Alice (qA) *)
          destruct e_st; simpl in HE; try qgt_bad_tx Hnr.
          destruct Henv as [-> [-> [-> ->]]]; simpl in HA.
          destruct aq;
            [ destruct Ha_s as [[[_ ->]|[[Hbad _]|[Hbad _]]] Hqa_lk]; try discriminate
            | destruct Ha_s as [Hbad _]; discriminate
            | destruct Ha_s as [Hbad _]; discriminate
            | destruct Ha_s as [rem [[[_ Hbad]|[_ Hbad]] _]]; discriminate
            | destruct Ha_s as [[Hbad|[Hbad|[? Hbad]]] _]; discriminate
            | destruct Ha_s as [rem [_ [Hbad _]]]; discriminate
            | destruct Ha_s as [[Hbad|Hbad] _]; discriminate ].
          destruct (step_comm_Q_val qs s Env Alice l QGT.l_A_in v qA qs' s' r1 _ _ HE HA Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [HqA' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite HqA_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists s_st, E1, A1, B0, (Q_Run AQ_Pre bq); repeat split; try (qgt_unf_two Env Alice Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists qa, qb, Alice, Env, Source, ob; repeat split; try assumption.
             ++ right; left; auto.
             ++ rewrite Hneq1 by congruence; exact Hqa_lk.
             ++ qgt_pres_Hb bq Hneq1 Hb_s.
             ++ rewrite Hneq1 by congruence; exact HqB_lk.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Env -> Bob (qB) *)
          destruct e_st; simpl in HE; try qgt_bad_tx Hnr.
          destruct Henv as [-> [-> [-> Ha_ok]]]; simpl in HB.
          destruct bq;
            [ destruct Hb_s as [[[_ ->]|[[Hbad _]|[Hbad _]]] Hqb_lk]; try discriminate
            | destruct Hb_s as [Hbad _]; discriminate
            | destruct Hb_s as [Hbad _]; discriminate
            | destruct Hb_s as [rem [[[_ Hbad]|[_ Hbad]] _]]; discriminate
            | destruct Hb_s as [[Hbad|[? [Hbad|Hbad]]] _]; discriminate
            | destruct Hb_s as [rem [_ [Hbad _]]]; discriminate
            | destruct Hb_s as [[Hbad|Hbad] _]; discriminate ].
          destruct (step_comm_Q_val qs s Env Bob l QGT.l_B_in v qB qs' s' r1 _ _ HE HB Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [HqB' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite HqB_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists s_st, E2, a_st, B1, (Q_Run aq BQ_Pre); repeat split; try (qgt_unf_two Env Bob Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists qa, qb, Alice, Bob, oa, Source; repeat split; try assumption.
             ++ qgt_pres_Ha aq Hneq1 Ha_s.
             ++ right; left; auto.
             ++ rewrite Hneq1 by congruence; exact Hqb_lk.
             ++ rewrite Hneq1 by congruence; exact HqA_lk.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Alice -> Env (qA) *)
          destruct e_st; simpl in HE; try qgt_bad_tx Hnr.
          destruct aq;
            [ destruct Ha_s as [[[-> _]|[[-> _]|[-> _]]] _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [-> _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [-> _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [rem [[[_ ->]|[_ ->]] _]]; simpl in HA; try (destruct rem as [|[]]; simpl in HA); qgt_bad_tx Hnr
            | destruct Ha_s as [[->|[->|[? ->]]] _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r; simpl in HA; qgt_bad_tx Hnr]
            | destruct Ha_s as [[->| ->] Hqa_none] ]; simpl in HA; [|qgt_bad_tx Hnr].
          destruct Henv as [-> [-> [_ Hb_ok]]].
          destruct (step_comm_Q_val qs s Alice Env l QGT.l_A_out v qA qs' s' r1 _ _ HA HE Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [HqA' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite HqA_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists s_st, E3, A11, b_st, (Q_Run (AQ_Done xa xb) bq); repeat split; try (qgt_unf_two Alice Env Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists qa, qb, Env, Bob, oa, ob; repeat split; try assumption.
             ++ right; reflexivity.
             ++ rewrite Hneq1 by congruence; exact Hqa_none.
             ++ qgt_pres_Hb bq Hneq1 Hb_s.
             ++ rewrite Hneq1 by congruence; exact HqB_lk.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Alice -> Bob (xa) *)
          destruct aq;
            [ destruct Ha_s as [[[-> _]|[[-> _]|[-> _]]] _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [-> _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [-> _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [rem [[[_ ->]|[_ ->]] _]]; simpl in HA; try (destruct rem as [|[]]; simpl in HA); qgt_bad_tx Hnr
            | destruct Ha_s as [[->|[->|[xb' ->]]] Hqa_none]
            | destruct Ha_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r; simpl in HA; qgt_bad_tx Hnr]
            | destruct Ha_s as [[->| ->] _]; simpl in HA; qgt_bad_tx Hnr ]; simpl in HA; try qgt_bad_tx Hnr.
          destruct bq;
            [ destruct Hb_s as [[[-> _]|[[-> _]|[-> _]]] _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [-> _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [-> _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [rem [[[_ ->]|[_ ->]] _]]; simpl in HB; try (destruct rem as [|[]]; simpl in HB); qgt_bad_tx Hnr
            | destruct Hb_s as [[->|[xa' [->| ->]]] Hqb_none]
            | destruct Hb_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r; simpl in HB; qgt_bad_tx Hnr]
            | destruct Hb_s as [[->| ->] _]; simpl in HB; qgt_bad_tx Hnr ]; simpl in HB; try qgt_bad_tx Hnr.
          destruct (step_comm_C_val qs s Alice Bob l QGT.l_xa v (Primitives.Bool xa) qs' s' r1 _ _
            ltac:(intros ? Heq; discriminate) HA HB Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q qs'.
          eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists s_st, e_st, (A7 xa), (B7 xa xb), (Q_Run (AQ_Meas xa) (BQ_Meas xb)); repeat split; try (qgt_unf_two Alice Bob Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [exact Hdim0|exact Hamp0]].
          -- exists qa, qb, oA, oB, oa, ob; repeat split; try assumption.
             ++ qgt_pres_env e_st Henv.
             ++ right; left; reflexivity.
             ++ right; exists xa; left; reflexivity.
        * (* Bob -> Env (qB) *)
          destruct e_st; simpl in HE; try qgt_bad_tx Hnr.
          destruct bq;
            [ destruct Hb_s as [[[-> _]|[[-> _]|[-> _]]] _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [-> _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [-> _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [rem [[[_ ->]|[_ ->]] _]]; simpl in HB; try (destruct rem as [|[]]; simpl in HB); qgt_bad_tx Hnr
            | destruct Hb_s as [[->|[? [->| ->]]] _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r; simpl in HB; qgt_bad_tx Hnr]
            | destruct Hb_s as [[->| ->] Hqb_none] ]; simpl in HB; [|qgt_bad_tx Hnr].
          destruct Henv as [-> [-> [-> _]]].
          destruct (step_comm_Q_val qs s Bob Env l QGT.l_B_out v qB qs' s' r1 _ _ HB HE Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [HqB' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite HqB_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists s_st, E4, A11, B11, (Q_Run aq (BQ_Done xa xb)); repeat split; try (qgt_unf_two Bob Env Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists qa, qb, Env, Env, oa, ob; repeat split; try assumption.
             ++ qgt_pres_Ha aq Hneq1 Ha_s.
             ++ right; reflexivity.
             ++ rewrite Hneq1 by congruence; exact Hqb_none.
             ++ rewrite Hneq1 by congruence; exact HqA_lk.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Bob -> Alice (xb) *)
          destruct bq;
            [ destruct Hb_s as [[[-> _]|[[-> _]|[-> _]]] _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [-> _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [-> _]; simpl in HB; qgt_bad_tx Hnr
            | destruct Hb_s as [rem [[[_ ->]|[_ ->]] _]]; simpl in HB; try (destruct rem as [|[]]; simpl in HB); qgt_bad_tx Hnr
            | destruct Hb_s as [[->|[xa' [->| ->]]] Hqb_none]
            | destruct Hb_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r; simpl in HB; qgt_bad_tx Hnr]
            | destruct Hb_s as [[->| ->] _]; simpl in HB; qgt_bad_tx Hnr ]; simpl in HB; try qgt_bad_tx Hnr.
          destruct aq;
            [ destruct Ha_s as [[[-> _]|[[-> _]|[-> _]]] _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [-> _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [-> _]; simpl in HA; qgt_bad_tx Hnr
            | destruct Ha_s as [rem [[[_ ->]|[_ ->]] _]]; simpl in HA; try (destruct rem as [|[]]; simpl in HA); qgt_bad_tx Hnr
            | destruct Ha_s as [[->|[->|[xb' ->]]] Hqa_none]
            | destruct Ha_s as [rem [Hrne [-> _]]]; destruct rem as [|op_r rem_r]; [contradiction | destruct op_r; simpl in HA; qgt_bad_tx Hnr]
            | destruct Ha_s as [[->| ->] _]; simpl in HA; qgt_bad_tx Hnr ]; simpl in HA; try qgt_bad_tx Hnr.
          simpl in Hcl1; subst xa'.
          destruct (step_comm_C_val qs s Bob Alice l QGT.l_xb v (Primitives.Bool xb) qs' s' r1 _ _
            ltac:(intros ? Heq; discriminate) HB HA Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q qs'.
          eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists s_st, e_st, (A8 xa xb), (B8 xa xb), (Q_Run (AQ_Meas xa) (BQ_Meas xb)); repeat split; try (qgt_unf_two Bob Alice Hunf Hnr).
          -- qgt_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [exact Hdim0|exact Hamp0]].
          -- exists qa, qb, oA, oB, oa, ob; repeat split; try assumption.
             ++ qgt_pres_env e_st Henv.
             ++ right; right; exists xb; reflexivity.
             ++ right; exists xa; right; reflexivity.
Qed.

Theorem QuantumGateTeleportation_correct : QuantumGateTeleportation_correct_spec.
Proof.
  intros qs0 end_state qA qB iA iB actions pi Hms Hfin HqAB HqA0 HqB0.
  eapply qgt_inv_step with (qs := qs0) (s := QGT.gate_teleportation qA qB);
    [exact HqAB|exact HqA0|exact HqB0| |exact Hms|exact Hfin].
  exists S0, E0, A0, B0, (Q_Prep S0).
  split; [unfold QGT.gate_teleportation; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [unfold QGT.gate_teleportation; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [unfold QGT.gate_teleportation; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [unfold QGT.gate_teleportation; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [intros pt H1 H2 H3 H4; unfold QGT.gate_teleportation; repeat rewrite insert_neq by congruence; reflexivity|].
  split.
  - exists Complex.C1; split; [exact C1_neq_C0|split; [reflexivity|intro g; simpl; lca]].
  - split; [reflexivity | split; [left; repeat split; try reflexivity; assumption | intros; reflexivity]].
Qed.
