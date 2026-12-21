(** * Functional Correctness of Quantum Secret Sharing (Arbitrary Input States)
    ===========================================================================

    Proves [CorrectnessSpecs.SecretSharing_correct_spec] with zero [Admitted]
    proofs and zero new axioms, for any well-formed input quantum state of any
    dimension [N >= 1] and any input qubit reference [q] at any wire index
    [i < N] (possibly arbitrarily entangled with [N - 1] spectators).
*)

From SQIR Require Import SQIR UnitaryOps.
Require Import Reals Nat Bool List Lia.
Require Import Automation FMap header Primitives Process ExamplesHelpers.
Require Import FunctionalCorrectnessHelpers StateSpecHelpers CorrectnessSpecs.
Require Import BasisSemantics StepSemantics.
Require SecretSharing.

Local Open Scope nat_scope.

Module SS := SecretSharing.

(** ** 1. Single-Qubit Phase/Bit-Flip Helpers for Charlie's Reconstruction *)

Definition sgn_c (b : bool) : Complex.C :=
  if b then (-Complex.C1)%C else Complex.C1.

Definition ss_dst (i N w : nat) : nat :=
  if w =? i then N - 1 else shift_wire_index i w.

Lemma ss_dst_in_bounds : forall i N w, i < N -> w < N -> ss_dst i N w < N.
Proof.
  intros i N w Hi Hw; unfold ss_dst.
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

Definition z_ops (b : bool) : list u1_op := if b then OpS :: OpS :: nil else nil.
Definition x_ops (b : bool) : list u1_op := if b then OpH :: OpS :: OpS :: OpH :: nil else nil.
Definition ss_ops (m n o : bool) : list u1_op := z_ops o ++ z_ops m ++ x_ops n.

Lemma eval_z_ops : forall c f b,
  eval_u1_fn (z_ops c) f b = (sgn_c (c && b) * f b)%C.
Proof.
  intros c f b; destruct c, b; unfold z_ops, sgn_c; simpl; try lca.
Qed.

Lemma eval_x_ops : forall c f b,
  eval_u1_fn (x_ops c) f b = f (xorb c b).
Proof.
  intros c f b; destruct c; unfold x_ops; [rewrite eval_u1_X; destruct b; reflexivity | simpl; reflexivity].
Qed.

Lemma ss_ops_spec : forall m n o : bool,
  exists c : Complex.C, c <> Complex.C0 /\
    forall (f : bool -> Complex.C) (b : bool),
      eval_u1_fn (ss_ops m n o)
        (fun x => (sgn_c (o && x) * sgn_c (m && xorb n x) * f (xorb n x))%C) b =
      (c * f b)%C.
Proof.
  intros m n o.
  exists (sgn_c (m && n))%C.
  split; [destruct (m && n); unfold sgn_c; try exact C1_neq_C0; intro H; inversion H; lra|].
  intros f b; unfold ss_ops.
  rewrite !eval_u1_fn_app.
  rewrite eval_x_ops.
  rewrite eval_z_ops.
  rewrite eval_z_ops.
  destruct m, n, o, b; unfold sgn_c; simpl; lca.
Qed.

(** ** 2. Participant Stage Automata *)

Inductive S_stage :=
| S0
| S1 (a : qubit_reference)
| S2 (a b : qubit_reference)
| S3 (a b c : qubit_reference)
| S4 (a b c : qubit_reference)
| S5 (a b c : qubit_reference)
| S6 (a b c : qubit_reference)
| S7 (a b c : qubit_reference)
| S8 (a b c : qubit_reference)
| S9.

Inductive E_stage :=
| E0
| E1
| E2 (q_out : qubit_reference).

Inductive A_stage :=
| A0
| A1
| A2 (a : qubit_reference)
| A3 (a : qubit_reference)
| A4 (a : qubit_reference)
| A5 (a : qubit_reference) (m : bool)
| A6 (m n : bool)
| A7 (n : bool)
| A8.

Inductive B_stage :=
| B0
| B1 (b : qubit_reference)
| B2 (b : qubit_reference)
| B3 (o : bool)
| B4.

Inductive C_stage :=
| C0
| C1 (c : qubit_reference)
| C2 (c : qubit_reference) (m : bool)
| C3 (c : qubit_reference) (m n : bool)
| C_if_o (c : qubit_reference) (m n o : bool)
| C_if_m (c : qubit_reference) (m n o : bool)
| C_if_n (c : qubit_reference) (m n o : bool)
| C_u1 (c : qubit_reference) (m n o : bool) (done rem : list u1_op) (after : nat)
| C_send (c : qubit_reference)
| C_done.

Definition proc_S (st : S_stage) : process :=
  match st with
  | S0 => SS.P_S
  | S1 a => subst_env_proc (QVal a :: nil) 0
      (p_newq (p_newq (H (Var 2) (CNOT (Var 2) (Var 1) (CNOT (Var 1) (Var 0)
        (Alice .+ SS.l_GHZ <. Var 2 .>; (Bob .+ SS.l_GHZ <. Var 1 .>; (Charlie .+ SS.l_GHZ <. Var 0 .>; (p_end nil)))))))))
  | S2 a b => subst_env_proc (QVal b :: QVal a :: nil) 0
      (p_newq (H (Var 2) (CNOT (Var 2) (Var 1) (CNOT (Var 1) (Var 0)
        (Alice .+ SS.l_GHZ <. Var 2 .>; (Bob .+ SS.l_GHZ <. Var 1 .>; (Charlie .+ SS.l_GHZ <. Var 0 .>; (p_end nil))))))))
  | S3 a b c => H (Val (QVal a)) (CNOT (Val (QVal a)) (Val (QVal b)) (CNOT (Val (QVal b)) (Val (QVal c))
      (Alice .+ SS.l_GHZ <. Val (QVal a) .>; (Bob .+ SS.l_GHZ <. Val (QVal b) .>; (Charlie .+ SS.l_GHZ <. Val (QVal c) .>; (p_end nil))))))
  | S4 a b c => CNOT (Val (QVal a)) (Val (QVal b)) (CNOT (Val (QVal b)) (Val (QVal c))
      (Alice .+ SS.l_GHZ <. Val (QVal a) .>; (Bob .+ SS.l_GHZ <. Val (QVal b) .>; (Charlie .+ SS.l_GHZ <. Val (QVal c) .>; (p_end nil)))))
  | S5 a b c => CNOT (Val (QVal b)) (Val (QVal c))
      (Alice .+ SS.l_GHZ <. Val (QVal a) .>; (Bob .+ SS.l_GHZ <. Val (QVal b) .>; (Charlie .+ SS.l_GHZ <. Val (QVal c) .>; (p_end nil))))
  | S6 a b c => Alice .+ SS.l_GHZ <. Val (QVal a) .>; (Bob .+ SS.l_GHZ <. Val (QVal b) .>; (Charlie .+ SS.l_GHZ <. Val (QVal c) .>; (p_end nil)))
  | S7 _ b c => Bob .+ SS.l_GHZ <. Val (QVal b) .>; (Charlie .+ SS.l_GHZ <. Val (QVal c) .>; (p_end nil))
  | S8 _ _ c => Charlie .+ SS.l_GHZ <. Val (QVal c) .>; (p_end nil)
  | S9 => p_end nil
  end.

Definition proc_E (q : qubit_reference) (st : E_stage) : process :=
  match st with
  | E0 => SS.P_E q
  | E1 => Charlie .& SS.l_c .; (p_end (Var 0 :: nil))
  | E2 q_out => p_end (Val (QVal q_out) :: nil)
  end.

Definition proc_A (q : qubit_reference) (st : A_stage) : process :=
  match st with
  | A0 => SS.P_A
  | A1 => Source .& SS.l_GHZ .;
      (CNOT (Val (QVal q)) (Var 0) (H (Val (QVal q)) (p_measure (Val (QVal q)) (p_measure (Var 1)
        (Charlie .+ SS.l_m <. Var 1 .>; (Charlie .+ SS.l_n <. Var 0 .>; (p_end nil)))))))
  | A2 a => CNOT (Val (QVal q)) (Val (QVal a)) (H (Val (QVal q)) (p_measure (Val (QVal q)) (p_measure (Val (QVal a))
      (Charlie .+ SS.l_m <. Var 1 .>; (Charlie .+ SS.l_n <. Var 0 .>; (p_end nil))))))
  | A3 a => H (Val (QVal q)) (p_measure (Val (QVal q)) (p_measure (Val (QVal a))
      (Charlie .+ SS.l_m <. Var 1 .>; (Charlie .+ SS.l_n <. Var 0 .>; (p_end nil)))))
  | A4 a => p_measure (Val (QVal q)) (p_measure (Val (QVal a))
      (Charlie .+ SS.l_m <. Var 1 .>; (Charlie .+ SS.l_n <. Var 0 .>; (p_end nil))))
  | A5 a m => p_measure (Val (QVal a))
      (Charlie .+ SS.l_m <. Val (Primitives.Bool m) .>; (Charlie .+ SS.l_n <. Var 0 .>; (p_end nil)))
  | A6 m n => Charlie .+ SS.l_m <. Val (Primitives.Bool m) .>; (Charlie .+ SS.l_n <. Val (Primitives.Bool n) .>; (p_end nil))
  | A7 n => Charlie .+ SS.l_n <. Val (Primitives.Bool n) .>; (p_end nil)
  | A8 => p_end nil
  end.

Definition proc_B (st : B_stage) : process :=
  match st with
  | B0 => SS.P_B
  | B1 b => H (Val (QVal b)) (p_measure (Val (QVal b)) (Charlie .+ SS.l_o <. Var 0 .>; (p_end nil)))
  | B2 b => p_measure (Val (QVal b)) (Charlie .+ SS.l_o <. Var 0 .>; (p_end nil))
  | B3 o => Charlie .+ SS.l_o <. Val (Primitives.Bool o) .>; (p_end nil)
  | B4 => p_end nil
  end.

Definition charlie_cont (c : qubit_reference) (m n o : bool) (after : nat) : process :=
  match after with
  | 0 => SS.p_it (Val (Primitives.Bool m)) (Z (Val (QVal c)))
           (SS.p_it (Val (Primitives.Bool n)) (X (Val (QVal c)))
             (Env .+ SS.l_c <. Val (QVal c) .>; (p_end nil)))
  | 1 => SS.p_it (Val (Primitives.Bool n)) (X (Val (QVal c)))
           (Env .+ SS.l_c <. Val (QVal c) .>; (p_end nil))
  | _ => Env .+ SS.l_c <. Val (QVal c) .>; (p_end nil)
  end.

Definition proc_C (st : C_stage) : process :=
  match st with
  | C0 => SS.P_C
  | C1 c => Alice .& SS.l_m .; (Alice .& SS.l_n .; (Bob .& SS.l_o .;
      (SS.p_it (Var 0) (Z (Val (QVal c)))
        (SS.p_it (Var 2) (Z (Val (QVal c)))
          (SS.p_it (Var 1) (X (Val (QVal c)))
            (Env .+ SS.l_c <. Val (QVal c) .>; (p_end nil)))))))
  | C2 c m => Alice .& SS.l_n .; (Bob .& SS.l_o .;
      (SS.p_it (Var 0) (Z (Val (QVal c)))
        (SS.p_it (Val (Primitives.Bool m)) (Z (Val (QVal c)))
          (SS.p_it (Var 1) (X (Val (QVal c)))
            (Env .+ SS.l_c <. Val (QVal c) .>; (p_end nil))))))
  | C3 c m n => Bob .& SS.l_o .;
      (SS.p_it (Var 0) (Z (Val (QVal c)))
        (SS.p_it (Val (Primitives.Bool m)) (Z (Val (QVal c)))
          (SS.p_it (Val (Primitives.Bool n)) (X (Val (QVal c)))
            (Env .+ SS.l_c <. Val (QVal c) .>; (p_end nil)))))
  | C_if_o c m n o =>
      SS.p_it (Val (Primitives.Bool o)) (Z (Val (QVal c))) (charlie_cont c m n o 0)
  | C_if_m c m n o => charlie_cont c m n o 0
  | C_if_n c m n o => charlie_cont c m n o 1
  | C_u1 c m n o _ rem after => run_u1 rem c (charlie_cont c m n o after)
  | C_send c => Env .+ SS.l_c <. Val (QVal c) .>; (p_end nil)
  | C_done => p_end nil
  end.

Lemma proc_S_nonrec : forall st R, proc_S st <> p_rec R.
Proof. intros []; simpl; discriminate. Qed.
Lemma proc_E_nonrec : forall q st R, proc_E q st <> p_rec R.
Proof. intros q []; simpl; discriminate. Qed.
Lemma proc_A_nonrec : forall q st R, proc_A q st <> p_rec R.
Proof. intros q []; simpl; discriminate. Qed.
Lemma proc_B_nonrec : forall st R, proc_B st <> p_rec R.
Proof. intros []; simpl; discriminate. Qed.
Lemma proc_C_nonrec : forall st R, proc_C st <> p_rec R.
Proof. intros []; simpl; try discriminate; destruct rem as [|[]]; simpl; try discriminate; destruct after as [|[|?]]; simpl; discriminate. Qed.

(** ** 3. Factored GHZ-Teleportation Quantum Invariant *)

Inductive AQ_stage :=
| AQ_Pre
| AQ_AfterCNOT
| AQ_AfterH
| AQ_AfterMeasQ (m : bool)
| AQ_AfterMeasA (m n : bool).

Inductive BQ_stage :=
| BQ_Pre
| BQ_AfterH
| BQ_AfterMeasB (o : bool).

Inductive SS_qstate :=
| Q_Prep (s_st : S_stage)
| Q_Run (aq : AQ_stage) (bq : BQ_stage)
| Q_Charlie (m n o : bool) (done : list u1_op)
| Q_Done.

Definition aq_alive_q (aq : AQ_stage) : bool :=
  match aq with AQ_Pre | AQ_AfterCNOT | AQ_AfterH => true | _ => false end.
Definition aq_alive_a (aq : AQ_stage) : bool :=
  match aq with AQ_AfterMeasA _ _ => false | _ => true end.
Definition bq_alive_b (bq : BQ_stage) : bool :=
  match bq with BQ_AfterMeasB _ => false | _ => true end.

Definition ss_Nbase (N : nat) (aq : AQ_stage) : nat :=
  if aq_alive_q aq then N else N - 1.
Definition ss_wa (N : nat) (aq : AQ_stage) : nat := ss_Nbase N aq.
Definition ss_wb (N : nat) (aq : AQ_stage) (bq : BQ_stage) : nat :=
  ss_Nbase N aq + (if aq_alive_a aq then 1 else 0).
Definition ss_wc (N : nat) (aq : AQ_stage) (bq : BQ_stage) : nat :=
  ss_Nbase N aq + (if aq_alive_a aq then 1 else 0) + (if bq_alive_b bq then 1 else 0).

Definition alice_ss_amp (N i : nat) (v0 : state_vector N) (aq : AQ_stage)
    (g : nat -> bool) (bc : bool) : Complex.C :=
  let wa := ss_wa N aq in
  match aq with
  | AQ_Pre => if Bool.eqb (g wa) bc then amp N v0 g else Complex.C0
  | AQ_AfterCNOT => if Bool.eqb (g wa) (xorb (g i) bc) then amp N v0 g else Complex.C0
  | AQ_AfterH => (sgn_c (g i && xorb (g wa) bc) * amp N v0 (upd_bit g i (xorb (g wa) bc)))%C
  | AQ_AfterMeasQ m => (sgn_c (m && xorb (g wa) bc) * amp N v0 (ins_bit i (xorb (g wa) bc) g))%C
  | AQ_AfterMeasA m n => (sgn_c (m && xorb n bc) * amp N v0 (fun w => if w =? i then xorb n bc else g (shift_wire_index i w)))%C
  end.

Definition bob_ss_fac (N : nat) (aq : AQ_stage) (bq : BQ_stage)
    (g : nat -> bool) (bc : bool) : Complex.C :=
  let wb := ss_wb N aq bq in
  match bq with
  | BQ_Pre => if Bool.eqb (g wb) bc then Complex.C1 else Complex.C0
  | BQ_AfterH => sgn_c (g wb && bc)
  | BQ_AfterMeasB o => sgn_c (o && bc)
  end.

Definition ss_qamp (N i : nat) (v0 : state_vector N) (qst : SS_qstate)
    (M : nat) (v : state_vector M) : Prop :=
  exists c : Complex.C, c <> Complex.C0 /\
  match qst with
  | Q_Prep S0 => M = N /\ forall g, amp M v g = (c * amp N v0 g)%C
  | Q_Prep (S1 _) => M = S N /\ forall g, amp M v g = (c * (if g N then Complex.C0 else amp N v0 g))%C
  | Q_Prep (S2 _ _) => M = S (S N) /\ forall g, amp M v g = (c * (if orb (g N) (g (S N)) then Complex.C0 else amp N v0 g))%C
  | Q_Prep (S3 _ _ _) => M = S (S (S N)) /\ forall g, amp M v g = (c * (if orb (orb (g N) (g (S N))) (g (S (S N))) then Complex.C0 else amp N v0 g))%C
  | Q_Prep (S4 _ _ _) => M = S (S (S N)) /\ forall g, amp M v g = (c * (if orb (g (S N)) (g (S (S N))) then Complex.C0 else amp N v0 g))%C
  | Q_Prep (S5 _ _ _) => M = S (S (S N)) /\ forall g, amp M v g = (c * (if andb (Bool.eqb (g N) (g (S N))) (negb (g (S (S N)))) then amp N v0 g else Complex.C0))%C
  | Q_Prep _ => M = S (S (S N)) /\ forall g, amp M v g = (c * (if andb (Bool.eqb (g N) (g (S N))) (Bool.eqb (g (S N)) (g (S (S N)))) then amp N v0 g else Complex.C0))%C
  | Q_Run aq bq =>
      let wc := ss_wc N aq bq in
      M = S wc /\
      forall g, amp M v g = (c * bob_ss_fac N aq bq g (g wc) * alice_ss_amp N i v0 aq g (g wc))%C
  | Q_Charlie m n o done =>
      M = N /\
      forall g, amp M v g =
        (c * eval_u1_fn done
               (fun x => (sgn_c (o && x) * sgn_c (m && xorb n x) *
                 amp N v0 (fun w => if w =? i then xorb n x else g (shift_wire_index i w)))%C)
               (g (N - 1)%nat))%C
  | Q_Done =>
      M = N /\ forall g, amp M v g = (c * amp N v0 (fun w => g (ss_dst i N w)))%C
  end.

Definition ss_inv (qs0 : quantum_state) (q : qubit_reference) (i : nat)
    (qs : quantum_state) (s : session) : Prop :=
  let N := qstate_dim qs0 in
  let v0 := qstate_vec qs0 in
  exists (s_st : S_stage) (e_st : E_stage) (a_st : A_stage) (b_st : B_stage) (c_st : C_stage) (qst : SS_qstate),
    s Source = Some (proc_S s_st) /\
    s Env = Some (proc_E q e_st) /\
    s Alice = Some (proc_A q a_st) /\
    s Bob = Some (proc_B b_st) /\
    s Charlie = Some (proc_C c_st) /\
    (forall pt, pt <> Source -> pt <> Env -> pt <> Alice -> pt <> Bob -> pt <> Charlie -> s pt = None) /\
    ss_qamp N i v0 qst (qstate_dim qs) (qstate_vec qs) /\
    match qst with
    | Q_Prep s_st' =>
        s_st = s_st' /\ b_st = B0 /\ c_st = C0 /\
        ((a_st = A0 /\ e_st = E0 /\ qstate_map qs q = Some (Env, i)) \/
         (a_st = A1 /\ e_st = E1 /\ qstate_map qs q = Some (Alice, i))) /\
        match s_st' with
        | S0 => (forall r, r <> q -> qstate_map qs r = qstate_map qs0 r)
        | S1 a => qstate_map qs0 a = None /\ a <> q /\ qstate_map qs a = Some (Source, N) /\
            (forall r, r <> q -> r <> a -> qstate_map qs r = qstate_map qs0 r)
        | S2 a b => qstate_map qs0 a = None /\ qstate_map qs0 b = None /\ a <> q /\ b <> q /\ a <> b /\
            qstate_map qs a = Some (Source, N) /\ qstate_map qs b = Some (Source, S N) /\
            (forall r, r <> q -> r <> a -> r <> b -> qstate_map qs r = qstate_map qs0 r)
        | S3 a b c | S4 a b c | S5 a b c =>
            qstate_map qs0 a = None /\ qstate_map qs0 b = None /\ qstate_map qs0 c = None /\
            a <> q /\ b <> q /\ c <> q /\ a <> b /\ a <> c /\ b <> c /\
            qstate_map qs a = Some (Source, N) /\ qstate_map qs b = Some (Source, S N) /\ qstate_map qs c = Some (Source, S (S N)) /\
            (forall r, r <> q -> r <> a -> r <> b -> r <> c -> qstate_map qs r = qstate_map qs0 r)
        | _ => False
        end
    | Q_Run aq bq =>
        exists a b c o_q o_a o_b o_c,
          qstate_map qs0 a = None /\ qstate_map qs0 b = None /\ qstate_map qs0 c = None /\
          a <> q /\ b <> q /\ c <> q /\ a <> b /\ a <> c /\ b <> c /\
          (* Source ownership sync *)
          ((s_st = S6 a b c /\ o_a = Source /\ o_b = Source /\ o_c = Source) \/
           (s_st = S7 a b c /\ o_a = Alice  /\ o_b = Source /\ o_c = Source) \/
           (s_st = S8 a b c /\ o_a = Alice  /\ o_b = Bob    /\ o_c = Source) \/
           (s_st = S9       /\ o_a = Alice  /\ o_b = Bob    /\ o_c = Charlie)) /\
          (* Alice / Env / aq sync *)
          (match aq with
           | AQ_Pre =>
               ((a_st = A0 /\ e_st = E0 /\ o_q = Env) \/
                (a_st = A1 /\ e_st = E1 /\ o_q = Alice) \/
                (a_st = A2 a /\ e_st = E1 /\ o_q = Alice /\ o_a = Alice)) /\
               qstate_map qs q = Some (o_q, i) /\ qstate_map qs a = Some (o_a, ss_wa N aq)
           | AQ_AfterCNOT =>
               a_st = A3 a /\ e_st = E1 /\ o_q = Alice /\ o_a = Alice /\
               qstate_map qs q = Some (Alice, i) /\ qstate_map qs a = Some (Alice, ss_wa N aq)
           | AQ_AfterH =>
               a_st = A4 a /\ e_st = E1 /\ o_q = Alice /\ o_a = Alice /\
               qstate_map qs q = Some (Alice, i) /\ qstate_map qs a = Some (Alice, ss_wa N aq)
           | AQ_AfterMeasQ m =>
               a_st = A5 a m /\ e_st = E1 /\ o_a = Alice /\
               qstate_map qs q = None /\ qstate_map qs a = Some (Alice, ss_wa N aq)
           | AQ_AfterMeasA m n =>
               e_st = E1 /\
               ((a_st = A6 m n) \/ (a_st = A7 n) \/ (a_st = A8)) /\
               qstate_map qs q = None /\ qstate_map qs a = None
           end) /\
          (* Bob / bq sync *)
          (match bq with
           | BQ_Pre =>
               ((b_st = B0 /\ o_b = Source) \/ (b_st = B1 b /\ o_b = Bob)) /\
               qstate_map qs b = Some (o_b, ss_wb N aq bq)
           | BQ_AfterH =>
               b_st = B2 b /\ o_b = Bob /\ qstate_map qs b = Some (Bob, ss_wb N aq bq)
           | BQ_AfterMeasB o =>
               (b_st = B3 o \/ b_st = B4) /\ qstate_map qs b = None
           end) /\
          (* Charlie / classical-message sync *)
          ((c_st = C0 /\ o_c = Source /\
            (match a_st with A7 _ | A8 => False | _ => True end) /\
            (match b_st with B4 => False | _ => True end)) \/
           (c_st = C1 c /\ o_c = Charlie /\
            (match a_st with A7 _ | A8 => False | _ => True end) /\
            (match b_st with B4 => False | _ => True end)) \/
           (exists m n,
              aq = AQ_AfterMeasA m n /\ o_c = Charlie /\
              ((c_st = C2 c m /\ a_st = A7 n /\ (match b_st with B4 => False | _ => True end)) \/
               (c_st = C3 c m n /\ a_st = A8 /\ (match b_st with B4 => False | _ => True end))))) /\
          qstate_map qs c = Some (o_c, ss_wc N aq bq) /\
          (forall r, r <> q -> r <> a -> r <> b -> r <> c ->
             qstate_map qs r =
               if aq_alive_q aq then qstate_map qs0 r
               else option_map (shift_qubit_index i) (qstate_map qs0 r))
    | Q_Charlie m n o done =>
        exists a b c rem,
          qstate_map qs0 a = None /\ qstate_map qs0 b = None /\ qstate_map qs0 c = None /\
          a <> q /\ b <> q /\ c <> q /\ a <> b /\ a <> c /\ b <> c /\
          s_st = S9 /\ e_st = E1 /\ a_st = A8 /\ b_st = B4 /\
          ((c_st = C_if_o c m n o /\ done = nil /\ rem = ss_ops m n o) \/
           (c_st = C_if_m c m n o /\ done = z_ops o /\ rem = z_ops m ++ x_ops n) \/
           (c_st = C_if_n c m n o /\ done = z_ops o ++ z_ops m /\ rem = x_ops n) \/
           (exists after, c_st = C_u1 c m n o done rem after /\ rem <> nil /\
              ((after = 0 /\ done ++ rem = z_ops o /\ True) \/
               (after = 1 /\ done ++ rem = z_ops o ++ z_ops m) \/
               (after = 2 /\ done ++ rem = ss_ops m n o)))) /\
          qstate_map qs q = None /\ qstate_map qs a = None /\ qstate_map qs b = None /\
          qstate_map qs c = Some (Charlie, N - 1) /\
          (forall r, r <> q -> r <> a -> r <> b -> r <> c ->
             qstate_map qs r = option_map (shift_qubit_index i) (qstate_map qs0 r))
    | Q_Done =>
        exists a b c,
          qstate_map qs0 a = None /\ qstate_map qs0 b = None /\ qstate_map qs0 c = None /\
          a <> q /\ b <> q /\ c <> q /\ a <> b /\ a <> c /\ b <> c /\
          s_st = S9 /\ a_st = A8 /\ b_st = B4 /\
          ((c_st = C_send c /\ e_st = E1 /\ qstate_map qs c = Some (Charlie, N - 1)) \/
           (c_st = C_done /\ e_st = E2 c /\ qstate_map qs c = Some (Env, N - 1))) /\
          qstate_map qs q = None /\ qstate_map qs a = None /\ qstate_map qs b = None /\
          (forall r, r <> q -> r <> a -> r <> b -> r <> c ->
             qstate_map qs r = option_map (shift_qubit_index i) (qstate_map qs0 r))
    end.

(** ** 4. Postcondition and Main Invariant Preservation *)

Lemma ss_inv_nonrec : forall qs0 q i qs s,
  ss_inv qs0 q i qs s ->
  forall pt P, s pt = Some P -> forall R, P <> p_rec R.
Proof.
  intros qs0 q i qs s [s_st [e_st [a_st [b_st [c_st [qst [HS [HE [HA [HB [HC [Hnone _]]]]]]]]]]]] pt P Hp.
  destruct (participant_dec pt Source) as [->|H1]; [rewrite HS in Hp; inversion Hp; subst; apply proc_S_nonrec|].
  destruct (participant_dec pt Env) as [->|H2]; [rewrite HE in Hp; inversion Hp; subst; apply proc_E_nonrec|].
  destruct (participant_dec pt Alice) as [->|H3]; [rewrite HA in Hp; inversion Hp; subst; apply proc_A_nonrec|].
  destruct (participant_dec pt Bob) as [->|H4]; [rewrite HB in Hp; inversion Hp; subst; apply proc_B_nonrec|].
  destruct (participant_dec pt Charlie) as [->|H5]; [rewrite HC in Hp; inversion Hp; subst; apply proc_C_nonrec|].
  rewrite Hnone in Hp by assumption; discriminate.
Qed.

Lemma ss_inv_post : forall qs0 q i qs s,
  ss_inv qs0 q i qs s ->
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
  intros qs0 q i qs s [s_st [e_st [a_st [b_st [c_st [qst [HS [HE [HA [HB [HC [Hnone [Hqamp Hst]]]]]]]]]]]]] Hfin Hq0.
  assert (Hi_lt : i < qstate_dim qs0) by (exact (quantum_map_lookup_lt qs0 q Env i Hq0)).
  assert (Hend_S : exists lz, proc_S s_st = p_end lz)
    by (destruct (Hfin Source _ HS) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_S_nonrec s_st)))).
  assert (Hend_E : exists lz, proc_E q e_st = p_end lz)
    by (destruct (Hfin Env _ HE) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_E_nonrec q e_st)))).
  assert (Hend_A : exists lz, proc_A q a_st = p_end lz)
    by (destruct (Hfin Alice _ HA) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_A_nonrec q a_st)))).
  assert (Hend_B : exists lz, proc_B b_st = p_end lz)
    by (destruct (Hfin Bob _ HB) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_B_nonrec b_st)))).
  assert (Hend_C : exists lz, proc_C c_st = p_end lz)
    by (destruct (Hfin Charlie _ HC) as [lz Hp]; exists lz; exact (eq_sym (precongP_nonrec _ _ Hp (proc_C_nonrec c_st)))).
  destruct qst;
  try solve [
    repeat match goal with
    | H : _ \/ _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    | H : exists _, _ |- _ => destruct H
    end; subst;
    unfold SS.P_S, SS.P_E, SS.P_A, SS.P_B, SS.P_C in *; simpl in *;
    try contradiction; try discriminate;
    match goal with
    | H : run_u1 ?rem _ (charlie_cont _ _ _ _ ?after) = p_end _ |- _ =>
        destruct rem as [|[]]; simpl in H; try discriminate H;
        destruct after as [|[|?]]; simpl in H; discriminate H
    end ].
  destruct Hst as [a [b [c [Ha0 [Hb0 [Hc0 [Haq [Hbq [Hcq [Hab [Hac [Hbc [-> [-> [-> [Hce [Hqq [Haa [Hbb Hspec]]]]]]]]]]]]]]]]]]].
  destruct Hce as [[-> [-> _]]|[-> [-> Hc_env]]];
    [destruct Hend_C as [? ?]; simpl in *; discriminate|].
  destruct Hqamp as [cc [Hcc [Hdim Hamp]]].
  exists c, (qstate_dim qs0 - 1), (ss_dst i (qstate_dim qs0)), Hdim.
  repeat split.
  - exact HE.
  - exact Hc_env.
  - exact Hdim.
  - intros i_in i_out Hin Hout.
    rewrite Hq0 in Hin; inversion Hin; subst i_in.
    rewrite Hc_env in Hout; inversion Hout; subst i_out.
    unfold ss_dst; rewrite Nat.eqb_refl; reflexivity.
  - intros r Hrq.
    destruct (qr_dec r a) as [->|Hra]; [left; split; [exact Ha0|intro; exact Haa]|].
    destruct (qr_dec r b) as [->|Hrb]; [left; split; [exact Hb0|intro; exact Hbb]|].
    destruct (qr_dec r c) as [->|Hrc]; [left; split; [exact Hc0|intro Hk; contradiction]|].
    pose proof (Hspec r Hrq Hra Hrb Hrc) as Hr_eq.
    destruct (qstate_map qs0 r) as [[ow idx]|] eqn:Hr0.
    + right; exists ow, idx, (shift_wire_index i idx); repeat split; try exact Hr_eq.
      * assert (Hidx_ne : idx <> i) by (intro Heq; subst idx; apply Hrq; exact (quantum_map_lookup_unique _ (proj2_sig (projT1 qs0)) r q ow Env i Hr0 Hq0)).
        unfold ss_dst; rewrite (proj2 (Nat.eqb_neq _ _) Hidx_ne); reflexivity.
    + left; split; [reflexivity|intro; exact Hr_eq].
  - apply ray_equiv_of_amp with (c := cc).
    + apply WF_transport_state_vector; exact (proj1 (proj2_sig (projT2 qs))).
    + apply perm_vec_wf.
    + exact Hcc.
    + intro g.
      rewrite amp_transport_state_vector.
      rewrite amp_perm_vec by (intros w Hw; apply ss_dst_in_bounds; assumption).
      exact (Hamp g).
Qed.

Lemma ss_inv_step : forall qs0 q i actions end_state pi,
  qstate_map qs0 q = Some (Env, i) ->
  forall qs s,
    ss_inv qs0 q i qs s ->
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
  assert (Hi_lt : i < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 q Env i Hq0).
  revert pi; induction actions as [|act la IH]; intros pi qs s Hinv Hms Hfin.
  - inversion Hms as [? ? s' Heq|]; subst.
    assert (Hinv' : ss_inv qs0 q i qs s').
    { destruct Hinv as [s_st [e_st [a_st [b_st [c_st [qst [HS [HE [HA [HB [HC [Hnone Hrest]]]]]]]]]]]].
      exists s_st, e_st, a_st, b_st, c_st, qst.
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HS|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HE|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HA|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HB|].
      split; [rewrite (equivalent_lookup _ _ _ Heq); exact HC|].
      split; [intros pt H1 H2 H3 H4 H5; rewrite (equivalent_lookup _ _ _ Heq); exact (Hnone pt H1 H2 H3 H4 H5)|].
      exact Hrest. }
    exact (ss_inv_post qs0 q i qs s' Hinv' Hfin Hq0).
  - inversion Hms as [|? [qs' s'] ? r1 r2 ? ? Hstep Htail]; subst.
    assert (Hnr := ss_inv_nonrec qs0 q i qs s Hinv).
    assert (Hpres := step_participants_present qs s act qs' s' r1 Hstep).
    destruct Hinv as [s_st [e_st [a_st [b_st [c_st [qst [HS [HE [HA [HB [HC [Hnone [Hqamp Hst]]]]]]]]]]]]].
    assert (Hact : match act with
                   | Tau pt => pt = Source \/ pt = Env \/ pt = Alice \/ pt = Bob \/ pt = Charlie
                   | Transmit p1 p2 _ _ =>
                       (p1 = Source \/ p1 = Env \/ p1 = Alice \/ p1 = Bob \/ p1 = Charlie) /\
                       (p2 = Source \/ p2 = Env \/ p2 = Alice \/ p2 = Bob \/ p2 = Charlie)
                   end).
    { destruct act as [pt|p1 p2 l v]; simpl in Hpres.
      - destruct (participant_dec pt Source); auto; destruct (participant_dec pt Env); auto;
        destruct (participant_dec pt Alice); auto; destruct (participant_dec pt Bob); auto;
        destruct (participant_dec pt Charlie); auto;
        exfalso; apply Hpres; exact (Hnone pt n n0 n1 n2 n3).
      - destruct Hpres as [H1 H2]; split;
        [destruct (participant_dec p1 Source); auto; destruct (participant_dec p1 Env); auto;
         destruct (participant_dec p1 Alice); auto; destruct (participant_dec p1 Bob); auto;
         destruct (participant_dec p1 Charlie); auto;
         exfalso; apply H1; exact (Hnone p1 n n0 n1 n2 n3)
        |destruct (participant_dec p2 Source); auto; destruct (participant_dec p2 Env); auto;
         destruct (participant_dec p2 Alice); auto; destruct (participant_dec p2 Bob); auto;
         destruct (participant_dec p2 Charlie); auto;
         exfalso; apply H2; exact (Hnone p2 n n0 n1 n2 n3)]. }
    Ltac ss_bad_tau :=
      unfold SS.P_S, SS.P_E, SS.P_A, SS.P_B, SS.P_C in *; simpl in *;
      match goal with
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_end _) |- _ =>
          exfalso; exact (step_end_inv _ _ _ _ _ _ _ Hp H)
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_send _ _ _ _) |- _ =>
          exfalso; exact (step_send_tau_inv _ _ _ _ _ _ _ _ _ _ Hp H)
      | H : step (_, _) (Tau ?p) _ _, Hp : ?s ?p = Some (p_recv _ _) |- _ =>
          exfalso; exact (step_recv_tau_inv _ _ _ _ _ _ _ _ Hp H)
      end.
    Ltac ss_bad_tx Hnr :=
      unfold SS.P_S, SS.P_E, SS.P_A, SS.P_B, SS.P_C in *; simpl in *;
      match goal with
      | H : step (_, _) (Transmit ?p ?p _ _) _ _, H1 : ?s ?p = Some ?P1 |- _ =>
          destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P1 H H1 H1 (Hnr _ _ H1) (Hnr _ _ H1))
            as [? [? [? [? ?]]]]; discriminate
      | H : step (_, _) (Transmit ?p1 ?p2 _ _) _ _, H1 : ?s ?p1 = Some ?P1, H2 : ?s ?p2 = Some ?P2 |- _ =>
          destruct (step_tx_from_nonrec _ _ _ _ _ _ _ _ _ P1 P2 H H1 H2 (Hnr _ _ H1) (Hnr _ _ H2))
            as [? [? [? [? ?]]]]; discriminate
      end.
    Ltac ss_none Hstep Hnone :=
      intros pt H1 H2 H3 H4 H5;
      match type of Hstep with
      | step (_, _) (Tau _) _ _ => eapply step_other_none_tau; [exact Hstep|exact (Hnone pt H1 H2 H3 H4 H5)]
      | step (_, _) (Transmit _ _ _ _) _ _ => eapply step_other_none_tx; [exact Hstep|exact (Hnone pt H1 H2 H3 H4 H5)]
      end.
    Ltac ss_nonrec_goal :=
      intro R;
      repeat match goal with
      | |- run_u1 ?ops _ _ <> _ => is_var ops; destruct ops as [|[]]
      | |- run_u1 (?o :: _) _ _ <> _ => is_var o; destruct o
      end;
      unfold SS.P_S, SS.P_E, SS.P_A, SS.P_B, SS.P_C, SS.p_it; simpl; try discriminate;
      try (apply proc_S_nonrec || apply proc_E_nonrec || apply proc_A_nonrec || apply proc_B_nonrec || apply proc_C_nonrec).
    Ltac ss_unf_one Hunf Hnr :=
      rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr);
      [repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption |
       ss_nonrec_goal].
    Ltac ss_unf_two p1 p2 Hunf Hnr :=
      rewrite (unfoldM_nonrec_eq _ _ Hunf ltac:(intros pt0 P0 Hp0;
        destruct (participant_dec pt0 p1); [subst; rewrite insert_eq in Hp0; inversion Hp0; subst P0; ss_nonrec_goal |
        rewrite insert_neq in Hp0 by congruence;
        destruct (participant_dec pt0 p2); [subst; rewrite insert_eq in Hp0; inversion Hp0; subst P0; ss_nonrec_goal |
        rewrite insert_neq in Hp0 by congruence; exact (Hnr _ _ Hp0)]]));
      repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption.
    Ltac ss_split_inv := split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    destruct qst as [s_st'|aq bq|m_val n_val o_val done|].
    - (* Q_Prep s_st' *)
      destruct Hst as [<- [-> [-> [Hae Hmap]]]].
      destruct Hqamp as [cc [Hcc Hqamp_st]].
      destruct act as [pt|p1 p2 l v].
      + (* Tau: only Source can step in Q_Prep *)
        destruct Hact as [->|[->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB, HC;
          try (destruct Hae as [[-> [-> _]]|[-> [-> _]]]; simpl in HE, HA; ss_bad_tau);
          try ss_bad_tau.
        destruct s_st as [|a|a b|a b c|a b c|a b c|a b c|a b c|a b c|]; simpl in HS; try ss_bad_tau; try contradiction;
          destruct Hqamp_st as [Hdim0 Hamp0].
        * (* S0: newq a *)
          destruct Hae as [[Hea [Haa Hq]]|[Hea [Haa Hq]]];
            destruct (step_newq_amp qs s Source _ qs' s' r1 HS Hstep)
              as [a [Hfresh [Hdim1 [Ha1 [Hneq1 [Hamp1 [Hunf _]]]]]]];
            (assert (Haq : a <> q) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (q, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) q _)); exact Hq]);
             assert (Ha0 : qstate_map qs0 a = None) by (destruct (qstate_map qs0 a) as [v'|] eqn:Ev; [exfalso; apply Hfresh; apply in_map_iff; exists (a, v'); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) a v')); rewrite Hmap; [exact Ev|exact Haq]]|reflexivity]);
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin];
             exists (S1 a), e_st, a_st, B0, C0, (Q_Prep (S1 a)); ss_split_inv;
            [ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_none Hstep Hnone
            |exists cc; split; [exact Hcc|split; [lia|intro g]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hamp0, Hdim0; destruct (g (qstate_dim qs0)); lca]
            |split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [first [left; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hq]|right; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hq]] | repeat split; try assumption; try (rewrite Hdim0 in Ha1; exact Ha1); intros r' Hr1 Hr2; rewrite Hneq1 by congruence; exact (Hmap r' Hr1)]]]]]).
        * (* S1 a: newq b *)
          destruct Hmap as [Ha0 [Haq [Ha Hspec]]].
          destruct Hae as [[Hea [Haa Hq]]|[Hea [Haa Hq]]];
            destruct (step_newq_amp qs s Source _ qs' s' r1 HS Hstep)
              as [b [Hfresh [Hdim1 [Hb1 [Hneq1 [Hamp1 [Hunf _]]]]]]];
            (assert (Hbq : b <> q) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (q, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) q _)); exact Hq]);
             assert (Hab : a <> b) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (b, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) b _)); exact Ha]);
             assert (Hb0 : qstate_map qs0 b = None) by (destruct (qstate_map qs0 b) as [v'|] eqn:Ev; [exfalso; apply Hfresh; apply in_map_iff; exists (b, v'); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) b v')); rewrite Hspec; [exact Ev|exact Hbq|congruence]]|reflexivity]);
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin];
             exists (S2 a b), e_st, a_st, B0, C0, (Q_Prep (S2 a b)); ss_split_inv;
             [ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_none Hstep Hnone
             |exists cc; split; [exact Hcc|split; [lia|intro g]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hamp0, Hdim0; destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))); simpl; lca]
             |split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [first [left; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hq]|right; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hq]] | repeat split; try assumption; try (rewrite Hneq1 by congruence; exact Ha); try (rewrite Hdim0 in Hb1; exact Hb1); intros r' Hr1 Hr2 Hr3; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2)]]]]]).
        * (* S2 a b: newq c *)
          destruct Hmap as [Ha0 [Hb0 [Haq [Hbq [Hab [Ha [Hb Hspec]]]]]]].
          destruct Hae as [[Hea [Haa Hq]]|[Hea [Haa Hq]]];
            destruct (step_newq_amp qs s Source _ qs' s' r1 HS Hstep)
              as [c [Hfresh [Hdim1 [Hc1 [Hneq1 [Hamp1 [Hunf _]]]]]]];
            (assert (Hcq : c <> q) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (q, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) q _)); exact Hq]);
             assert (Hac : a <> c) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (c, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) c _)); exact Ha]);
             assert (Hbc : b <> c) by (intro Heq; subst; apply Hfresh; apply in_map_iff; eexists (c, _); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) c _)); exact Hb]);
             assert (Hc0 : qstate_map qs0 c = None) by (destruct (qstate_map qs0 c) as [v'|] eqn:Ev; [exfalso; apply Hfresh; apply in_map_iff; exists (c, v'); split; [reflexivity|apply (proj2 (proj2 (specs _ _ _) c v')); rewrite Hspec; [exact Ev|exact Hcq|congruence|congruence]]|reflexivity]);
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin];
             exists (S3 a b c), e_st, a_st, B0, C0, (Q_Prep (S3 a b c)); ss_split_inv;
             [ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_unf_one Hunf Hnr|ss_none Hstep Hnone
             |exists cc; split; [exact Hcc|split; [lia|intro g]; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hamp0, Hdim0; destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))), (g (S (S (qstate_dim qs0)))); simpl; lca]
             |split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [first [left; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hq]|right; solve [repeat split; try assumption; try reflexivity; rewrite Hneq1 by congruence; exact Hq]] | repeat split; try assumption; try (rewrite Hneq1 by congruence; exact Ha); try (rewrite Hneq1 by congruence; exact Hb); try (rewrite Hdim0 in Hc1; exact Hc1); intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3)]]]]]).
        * (* S3: H a *)
          destruct Hmap as [Ha0 [Hb0 [Hc0 [Haq [Hbq [Hcq [Hab [Hac [Hbc [Ha [Hb [Hc Hspec]]]]]]]]]]]].
          destruct (step_unitary_1_amp qs s Source UH a _ qs' s' r1 Source (qstate_dim qs0) HS Ha Hstep)
            as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S4 a b c), e_st, a_st, B0, C0, (Q_Prep (S4 a b c)); repeat split; try assumption;
            try (ss_unf_one Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists (cc * inv_sqrt2)%C; split; [apply Cmult_neq_0; [exact Hcc|exact inv_sqrt2_neq0]|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UH by lia.
             rewrite Hdim0 in Hamp0; rewrite !Hamp0.
             rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) false) g) by (intros; apply upd_bit_neq; lia).
             rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) true) g) by (intros; apply upd_bit_neq; lia).
             rewrite !upd_bit_eq, !upd_bit_neq by lia.
             destruct (g (qstate_dim qs0)), (g (S (qstate_dim qs0))), (g (S (S (qstate_dim qs0)))); simpl; lca.
          -- destruct Hae as [[-> [-> Hq]]|[-> [-> Hq]]]; [left|right]; repeat split; try reflexivity; rewrite Hmap1; exact Hq.
          -- rewrite Hmap1; exact Ha.
          -- rewrite Hmap1; exact Hb.
          -- rewrite Hmap1; exact Hc.
          -- intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap1; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* S4: CNOT a b *)
          destruct Hmap as [Ha0 [Hb0 [Hc0 [Haq [Hbq [Hcq [Hab [Hac [Hbc [Ha [Hb [Hc Hspec]]]]]]]]]]]].
          destruct (step_unitary_2_amp qs s Source UCNOT a b _ qs' s' r1 Source (qstate_dim qs0) Source (S (qstate_dim qs0)) HS Ha Hb Hstep)
            as [Hdim1 [_ [_ [_ [_ [Hmap1 [Hamp1 [Hunf _]]]]]]]].
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S5 a b c), e_st, a_st, B0, C0, (Q_Prep (S5 a b c)); repeat split; try assumption;
            try (ss_unf_one Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UCNOT by lia.
             rewrite Hdim0 in Hamp0; rewrite Hamp0.
             destruct (g (qstate_dim qs0)) eqn:E1; simpl.
             ++ rewrite upd_bit_eq, upd_bit_neq by lia.
                rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (S (qstate_dim qs0)) (negb (g (S (qstate_dim qs0))))) g) by (intros; apply upd_bit_neq; lia).
                destruct (g (S (qstate_dim qs0))), (g (S (S (qstate_dim qs0)))); simpl; lca.
             ++ destruct (g (S (qstate_dim qs0))), (g (S (S (qstate_dim qs0)))); simpl; lca.
          -- destruct Hae as [[-> [-> Hq]]|[-> [-> Hq]]]; [left|right]; repeat split; try reflexivity; rewrite Hmap1; exact Hq.
          -- rewrite Hmap1; exact Ha.
          -- rewrite Hmap1; exact Hb.
          -- rewrite Hmap1; exact Hc.
          -- intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap1; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* S5: CNOT b c -> enter Q_Run AQ_Pre BQ_Pre *)
          destruct Hmap as [Ha0 [Hb0 [Hc0 [Haq [Hbq [Hcq [Hab [Hac [Hbc [Ha [Hb [Hc Hspec]]]]]]]]]]]].
          destruct (step_unitary_2_amp qs s Source UCNOT b c _ qs' s' r1 Source (S (qstate_dim qs0)) Source (S (S (qstate_dim qs0))) HS Hb Hc Hstep)
            as [Hdim1 [_ [_ [_ [_ [Hmap1 [Hamp1 [Hunf _]]]]]]]].
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S6 a b c), e_st, a_st, B0, C0, (Q_Run AQ_Pre BQ_Pre); repeat split; try assumption;
            try (ss_unf_one Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [unfold ss_wc, ss_Nbase; simpl; lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0, amp_UCNOT by lia.
             rewrite Hdim0 in Hamp0; rewrite Hamp0.
             unfold bob_ss_fac, alice_ss_amp, ss_wa, ss_wb, ss_wc, ss_Nbase; simpl.
             replace (qstate_dim qs0 + 1 + 1) with (S (S (qstate_dim qs0))) by lia.
             replace (qstate_dim qs0 + 1) with (S (qstate_dim qs0)) by lia.
             destruct (g (S (qstate_dim qs0))) eqn:E2; simpl.
             ++ rewrite upd_bit_eq, !upd_bit_neq by lia; rewrite E2.
                rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (S (S (qstate_dim qs0))) (negb (g (S (S (qstate_dim qs0)))))) g) by (intros; apply upd_bit_neq; lia).
                destruct (g (qstate_dim qs0)), (g (S (S (qstate_dim qs0)))); simpl; lca.
             ++ rewrite E2; destruct (g (qstate_dim qs0)), (g (S (S (qstate_dim qs0)))); simpl; lca.
          -- exists a, b, c, (match a_st with A0 => Env | _ => Alice end), Source, Source, Source; repeat split; try assumption.
             ++ left; auto.
             ++ destruct Hae as [[-> [-> Hq]]|[-> [-> Hq]]]; [left|right; left]; auto.
             ++ destruct Hae as [[-> [-> Hq]]|[-> [-> Hq]]]; rewrite Hmap1; exact Hq.
             ++ unfold ss_wa, ss_Nbase; simpl; rewrite Hmap1; exact Ha.
             ++ left; auto.
             ++ unfold ss_wb, ss_Nbase; simpl; rewrite Nat.add_1_r, Hmap1; exact Hb.
             ++ left; destruct Hae as [[-> _]|[-> _]]; auto.
             ++ unfold ss_wc, ss_Nbase; simpl; replace (qstate_dim qs0 + 1 + 1) with (S (S (qstate_dim qs0))) by lia; rewrite Hmap1; exact Hc.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; simpl; rewrite Hmap1; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
      + (* Transmit during Q_Prep: only Env -> Alice (q) *)
        destruct Hact as [[->|[->|[->|[->| ->]]]] [->|[->|[->|[->| ->]]]]];
          simpl in HS, HE, HA, HB, HC;
          try (destruct Hae as [[-> [-> _]]|[-> [-> _]]]; simpl in HE, HA; ss_bad_tx Hnr);
          try (destruct s_st; simpl in HS; try contradiction; destruct Hae as [[-> [-> _]]|[-> [-> _]]]; simpl in HE, HA; ss_bad_tx Hnr);
          try (destruct s_st; simpl in HS; try contradiction; ss_bad_tx Hnr);
          try ss_bad_tx Hnr.
        destruct Hae as [[-> [-> Hq]]|[-> [-> Hq]]]; simpl in HE, HA; [|ss_bad_tx Hnr].
        destruct (step_comm_Q_val qs s Env Alice l SS.l_Env_A v q qs' s' r1 _ _ HE HA Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hq' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        simpl in Hnth; inversion Hnth; subst Q.
        rewrite Hq in Hlk; inversion Hlk; subst old idx.
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists s_st, E1, A1, B0, C0, (Q_Prep s_st); ss_split_inv;
          [ss_unf_two Env Alice Hunf Hnr
          |ss_unf_two Env Alice Hunf Hnr
          |ss_unf_two Env Alice Hunf Hnr
          |ss_unf_two Env Alice Hunf Hnr
          |ss_unf_two Env Alice Hunf Hnr
          |ss_none Hstep Hnone
          |exists cc; split; [exact Hcc|destruct s_st; try contradiction; (destruct Hqamp_st as [Hdim0 Hamp0]; split; [lia|intro g; pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g)])]
          |split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [right; repeat split; try reflexivity; exact Hq'|destruct s_st; try contradiction; repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; try assumption; try (rewrite Hneq1 by congruence; assumption); intros; rewrite Hneq1 by congruence; auto]]]]].
    - (* Q_Run aq bq *)
      destruct Hst as [a [b [c [o_q [o_a [o_b [o_c
        [Ha0 [Hb0 [Hc0 [Haq [Hbq [Hcq [Hab [Hac [Hbc
        [Hsrc_sync [Halice_sync [Hbob_sync [Hchar_sync [Hc_lk Hspec]]]]]]]]]]]]]]]]]]]]].
      destruct Hqamp as [cc [Hcc [Hdim0 Hamp0]]].
      (* Note: in Q_Run, we destruct act and dispatch cleanly by participant *)
      destruct act as [pt|p1 p2 l v].
      + destruct Hact as [->|[->|[->|[->| ->]]]].
        * (* Source has no Tau in S6..S9 *)
          destruct Hsrc_sync as [[-> _]|[[-> _]|[[-> _]|[-> _]]]]; simpl in HS; ss_bad_tau.
        * (* Env has no Tau in E0/E1 *)
          destruct e_st; simpl in HE; try ss_bad_tau;
            destruct aq; destruct Halice_sync as [Ha_c _];
            repeat match goal with H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
            discriminate.
        * (* Tau Alice: CNOT q a, H q, meas q -> m, meas a -> n *)
          destruct aq.
          -- (* AQ_Pre: only A2 a can Tau (CNOT q a) *)
             destruct Halice_sync as [Hac' [Hq_lk Ha_lk]].
             destruct Hac' as [[-> [-> ->]]|[[-> [-> ->]]|[-> [-> [-> ->]]]]]; simpl in HA; try ss_bad_tau.
             destruct (step_unitary_2_amp qs s Alice UCNOT q a _ qs' s' r1 Alice i Alice (qstate_dim qs0) HA Hq_lk Ha_lk Hstep)
               as [Hdim1 [_ [_ [_ [_ [Hmap1 [Hamp1 [Hunf _]]]]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, E1, (A3 a), b_st, c_st, (Q_Run AQ_AfterCNOT bq); repeat split;
               try (ss_unf_one Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [exact (eq_trans Hdim1 Hdim0)|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1.
                rewrite H1, Hdim0, amp_UCNOT by (unfold ss_wc, ss_Nbase; simpl; lia).
                rewrite Hdim0 in Hamp0; rewrite Hamp0.
                unfold bob_ss_fac, alice_ss_amp, ss_wa, ss_wb, ss_wc, ss_Nbase; simpl.
                assert (Hb_inv : forall b0,
                  bob_ss_fac (qstate_dim qs0) AQ_Pre bq (upd_bit g (qstate_dim qs0) b0) (g (qstate_dim qs0 + 1 + (if bq_alive_b bq then 1 else 0))) =
                  bob_ss_fac (qstate_dim qs0) AQ_Pre bq g (g (qstate_dim qs0 + 1 + (if bq_alive_b bq then 1 else 0)))).
                { intro b0; unfold bob_ss_fac, ss_wb, ss_Nbase; simpl; destruct bq; try reflexivity; rewrite upd_bit_neq by lia; reflexivity. }
                destruct (g i) eqn:Egi; simpl.
                ** rewrite upd_bit_eq, upd_bit_neq by lia.
                   rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (upd_bit g (qstate_dim qs0) (negb (g (qstate_dim qs0)))) g) by (intros; apply upd_bit_neq; lia).
                   unfold bob_ss_fac, ss_wb, ss_Nbase; simpl.
                   destruct bq; rewrite ?upd_bit_neq by lia;
                     destruct (g (qstate_dim qs0)), (g _); simpl; lca.
                ** destruct bq; unfold bob_ss_fac, ss_wb, ss_Nbase; simpl;
                     destruct (g (qstate_dim qs0)), (g _); simpl; lca.
             ++ exists a, b, c, Alice, Alice, o_b, o_c; repeat split; try assumption;
                  try (rewrite Hmap1; assumption);
                  try (destruct Hchar_sync as [[-> [-> [_ ?]]]|[[-> [-> [_ ?]]]|[? [? [Hbad _]]]]]; [left; auto|right; left; auto|discriminate]).
          -- (* AQ_AfterCNOT: H q *)
             destruct Halice_sync as [-> [-> [-> [-> [Hq_lk Ha_lk]]]]].
             destruct (step_unitary_1_amp qs s Alice UH q _ qs' s' r1 Alice i HA Hq_lk Hstep)
               as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, E1, (A4 a), b_st, c_st, (Q_Run AQ_AfterH bq); repeat split;
               try (ss_unf_one Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exists (cc * inv_sqrt2)%C; split; [apply Cmult_neq_0; [exact Hcc|exact inv_sqrt2_neq0]|split; [exact (eq_trans Hdim1 Hdim0)|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1.
                rewrite H1, Hdim0, amp_UH by (unfold ss_wc, ss_Nbase; simpl; lia).
                rewrite Hdim0 in Hamp0; rewrite !Hamp0, !upd_bit_neq by (unfold ss_wa, ss_wb, ss_wc, ss_Nbase; simpl; lia).
                assert (Hamp_self : forall b0, g i = b0 -> amp (qstate_dim qs0) (qstate_vec qs0) (upd_bit g i b0) = amp (qstate_dim qs0) (qstate_vec qs0) g).
                { intros b0 Hb0'; apply amp_ext; intros k _; destruct (Nat.eq_dec k i) as [->|Hne]; [rewrite upd_bit_eq; symmetry; exact Hb0'|rewrite upd_bit_neq by exact Hne; reflexivity]. }
                unfold bob_ss_fac, alice_ss_amp, ss_wa, ss_wb, ss_wc, ss_Nbase; simpl.
                rewrite !upd_bit_eq.
                destruct bq; simpl; rewrite ?upd_bit_neq by lia;
                  [destruct (g i) eqn:Egi, (g (qstate_dim qs0)) eqn:Ega, (g (qstate_dim qs0 + 1 + 1)) eqn:Egc; try destruct (g (qstate_dim qs0 + 1))
                  |destruct (g i) eqn:Egi, (g (qstate_dim qs0)) eqn:Ega, (g (qstate_dim qs0 + 1 + 1)) eqn:Egc; try destruct (g (qstate_dim qs0 + 1))
                  |destruct (g i) eqn:Egi, (g (qstate_dim qs0)) eqn:Ega, (g (qstate_dim qs0 + 1 + 0)) eqn:Egc];
                  unfold sgn_c; simpl; rewrite ?(Hamp_self false) by exact Egi; rewrite ?(Hamp_self true) by exact Egi; lca.
             ++ exists a, b, c, Alice, Alice, o_b, o_c; repeat split; try assumption;
                  try (rewrite Hmap1; assumption);
                  try (destruct Hchar_sync as [[-> [-> [_ ?]]]|[[-> [-> [_ ?]]]|[? [? [Hbad _]]]]]; [left; auto|right; left; auto|discriminate]).
          -- (* AQ_AfterH: meas q -> m *)
             destruct Halice_sync as [-> [-> [-> [-> [Hq_lk Ha_lk]]]]].
             destruct (step_meas_amp qs s Alice q _ qs' s' r1 Alice i HA Hq_lk Hstep)
               as [m [rem [Hdim_r [Hdim_r' [cm [_ [Hcm [_ [_ [Hmap' [Hamp' Hunf]]]]]]]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, E1, (A5 a m), b_st, c_st, (Q_Run (AQ_AfterMeasQ m) bq); repeat split;
               try (ss_unf_one Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exists (cm * cc)%C; split; [apply Cmult_neq_0; [exact Hcm|exact Hcc]|split; [unfold ss_wc, ss_Nbase in *; simpl in *; lia|intro g]].
                pose proof (Hamp' g) as H1; rewrite !amp_transport_state_vector in H1.
                rewrite H1.
                assert (Hmid : amp (qstate_dim qs) (qstate_vec qs) (ins_bit i m g) = amp (S (ss_wc (qstate_dim qs0) AQ_AfterH bq)) (qstate_vec qs) (ins_bit i m g))
                  by (unfold amp; f_equal; f_equal; unfold ss_wc, ss_Nbase in *; simpl in *; lia).
                rewrite Hmid; rewrite Hdim0 in Hamp0; rewrite Hamp0.
                unfold alice_ss_amp, ss_wa, ss_wc, ss_Nbase; simpl.
                assert (Hwa : ins_bit i m g (qstate_dim qs0) = g (qstate_dim qs0 - 1)) by (rewrite ins_bit_gt by lia; reflexivity).
                assert (Hwb : ins_bit i m g (qstate_dim qs0 + 1) = g (qstate_dim qs0 - 1 + 1)) by (rewrite ins_bit_gt by lia; f_equal; lia).
                assert (Hwc : ins_bit i m g (qstate_dim qs0 + 1 + (if bq_alive_b bq then 1 else 0)) =
                              g (qstate_dim qs0 - 1 + 1 + (if bq_alive_b bq then 1 else 0))) by (rewrite ins_bit_gt by lia; f_equal; lia).
                rewrite ins_bit_eq, Hwa, Hwc.
                assert (Hbob_eq : bob_ss_fac (qstate_dim qs0) AQ_AfterH bq (ins_bit i m g)
                                    (g (qstate_dim qs0 - 1 + 1 + (if bq_alive_b bq then 1 else 0))) =
                                  bob_ss_fac (qstate_dim qs0) (AQ_AfterMeasQ m) bq g
                                    (g (qstate_dim qs0 - 1 + 1 + (if bq_alive_b bq then 1 else 0)))).
                { unfold bob_ss_fac, ss_wb, ss_Nbase; simpl; destruct bq; try reflexivity; rewrite Hwb; reflexivity. }
                rewrite Hbob_eq.
                rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0)
                  (upd_bit (ins_bit i m g) i (xorb (g (qstate_dim qs0 - 1)) (g (qstate_dim qs0 - 1 + 1 + (if bq_alive_b bq then 1 else 0)))))
                  (ins_bit i (xorb (g (qstate_dim qs0 - 1)) (g (qstate_dim qs0 - 1 + 1 + (if bq_alive_b bq then 1 else 0)))) g)).
                ** lca.
                ** intros k Hk; destruct (Nat.eq_dec k i) as [->|Hkni];
                     [rewrite upd_bit_eq, ins_bit_eq; reflexivity
                     |rewrite upd_bit_neq by exact Hkni; destruct (Nat.lt_ge_cases k i); [rewrite !ins_bit_lt by lia|rewrite !ins_bit_gt by lia]; reflexivity].
             ++ exists a, b, c, Alice, Alice, o_b, o_c; repeat split; try assumption.
                ** rewrite Hmap', remove_and_reindex_lookup_eq; reflexivity.
                ** rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Haq; rewrite Ha_lk; unfold ss_wa, ss_Nbase, shift_qubit_index, shift_wire_index; simpl; destruct (Nat.ltb_spec i (qstate_dim qs0)); [do 2 f_equal; lia | lia].
                ** destruct bq; destruct Hbob_sync as [Hbs Hbl];
                     [ split; [exact Hbs | rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hbq; rewrite Hbl; unfold ss_wb, ss_Nbase, shift_qubit_index, shift_wire_index; simpl; destruct (Nat.ltb_spec i (qstate_dim qs0 + 1)); [do 2 f_equal; lia | lia]]
                     | split; [exact Hbs | split; [exact (proj1 Hbl) | rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hbq; rewrite (proj2 Hbl); unfold ss_wb, ss_Nbase, shift_qubit_index, shift_wire_index; simpl; destruct (Nat.ltb_spec i (qstate_dim qs0 + 1)); [do 2 f_equal; lia | lia]]]
                     | split; [exact Hbs | rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hbq; rewrite Hbl; reflexivity] ].
                ** destruct Hchar_sync as [[-> [-> [_ ?]]]|[[-> [-> [_ ?]]]|[? [? [Hbad _]]]]]; [left; auto|right; left; auto|discriminate].
                ** rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hcq; rewrite Hc_lk; unfold ss_wc, ss_Nbase, shift_qubit_index, shift_wire_index; simpl; destruct (Nat.ltb_spec i (qstate_dim qs0 + 1 + (if bq_alive_b bq then 1 else 0))); [do 2 f_equal; lia | lia].
                ** intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hr1; rewrite Hspec by assumption; reflexivity.
          -- (* AQ_AfterMeasQ m: meas a -> n *)
             destruct Halice_sync as [-> [-> [-> [Hq_none Ha_lk]]]].
             destruct (step_meas_amp qs s Alice a _ qs' s' r1 Alice (qstate_dim qs0 - 1) HA Ha_lk Hstep)
               as [n [rem [Hdim_r [Hdim_r' [cm [_ [Hcm [_ [_ [Hmap' [Hamp' Hunf]]]]]]]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, E1, (A6 m n), b_st, c_st, (Q_Run (AQ_AfterMeasA m n) bq); repeat split;
               try (ss_unf_one Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exists (cm * cc)%C; split; [apply Cmult_neq_0; [exact Hcm|exact Hcc]|split; [unfold ss_wc, ss_Nbase in *; simpl in *; lia|intro g]].
                pose proof (Hamp' g) as H1; rewrite !amp_transport_state_vector in H1.
                rewrite H1.
                assert (Hmid : amp (qstate_dim qs) (qstate_vec qs) (ins_bit (qstate_dim qs0 - 1) n g) = amp (S (ss_wc (qstate_dim qs0) (AQ_AfterMeasQ m) bq)) (qstate_vec qs) (ins_bit (qstate_dim qs0 - 1) n g))
                  by (unfold amp; f_equal; f_equal; unfold ss_wc, ss_Nbase in *; simpl in *; lia).
                rewrite Hmid; rewrite Hdim0 in Hamp0; rewrite Hamp0.
                unfold alice_ss_amp, ss_wa, ss_wc, ss_Nbase; simpl.
                assert (Hwb : ins_bit (qstate_dim qs0 - 1) n g (qstate_dim qs0 - 1 + 1) = g (qstate_dim qs0 - 1 + 0))
                  by (rewrite ins_bit_gt by lia; f_equal; lia).
                assert (Hwc : ins_bit (qstate_dim qs0 - 1) n g (qstate_dim qs0 - 1 + 1 + (if bq_alive_b bq then 1 else 0)) =
                              g (qstate_dim qs0 - 1 + 0 + (if bq_alive_b bq then 1 else 0)))
                  by (rewrite ins_bit_gt by lia; f_equal; lia).
                rewrite ins_bit_eq, Hwc.
                assert (Hbob_eq : bob_ss_fac (qstate_dim qs0) (AQ_AfterMeasQ m) bq (ins_bit (qstate_dim qs0 - 1) n g)
                                    (g (qstate_dim qs0 - 1 + 0 + (if bq_alive_b bq then 1 else 0))) =
                                  bob_ss_fac (qstate_dim qs0) (AQ_AfterMeasA m n) bq g
                                    (g (qstate_dim qs0 - 1 + 0 + (if bq_alive_b bq then 1 else 0)))).
                { unfold bob_ss_fac, ss_wb, ss_Nbase; simpl; destruct bq; try reflexivity; rewrite Hwb; reflexivity. }
                rewrite Hbob_eq.
                rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0)
                  (ins_bit i (xorb n (g (qstate_dim qs0 - 1 + 0 + (if bq_alive_b bq then 1 else 0)))) (ins_bit (qstate_dim qs0 - 1) n g))
                  (fun w => if w =? i then xorb n (g (qstate_dim qs0 - 1 + 0 + (if bq_alive_b bq then 1 else 0))) else g (shift_wire_index i w))).
                ** lca.
                ** intros k Hk; destruct (Nat.lt_ge_cases k i) as [Hlt|Hge].
                   --- rewrite ins_bit_lt by exact Hlt; rewrite (proj2 (Nat.eqb_neq k i) ltac:(lia)), shift_wire_index_lt by exact Hlt; apply ins_bit_lt; lia.
                   --- destruct (Nat.eq_dec k i) as [->|Hgt]; [rewrite ins_bit_eq, Nat.eqb_refl; reflexivity|rewrite ins_bit_gt by lia; rewrite (proj2 (Nat.eqb_neq k i) Hgt), shift_wire_index_gt by lia; rewrite ins_bit_lt by lia; f_equal; lia].
             ++ exists a, b, c, o_q, Alice, o_b, o_c; repeat split; try assumption.
                ** left; reflexivity.
                ** rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite Hq_none; reflexivity.
                ** rewrite Hmap', remove_and_reindex_lookup_eq; reflexivity.
                ** destruct bq; destruct Hbob_sync as [Hbs Hbl];
                     [ split; [exact Hbs | rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite Hbl; unfold ss_wb, ss_Nbase, shift_qubit_index; simpl; rewrite shift_wire_index_gt by lia; do 2 f_equal; lia]
                     | split; [exact Hbs | split; [exact (proj1 Hbl) | rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite (proj2 Hbl); unfold ss_wb, ss_Nbase, shift_qubit_index; simpl; rewrite shift_wire_index_gt by lia; do 2 f_equal; lia]]
                     | split; [exact Hbs | rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite Hbl; reflexivity] ].
                ** destruct Hchar_sync as [[-> [-> [_ ?]]]|[[-> [-> [_ ?]]]|[? [? [Hbad _]]]]]; [left; auto|right; left; auto|discriminate].
                ** rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite Hc_lk; unfold ss_wc, ss_Nbase, shift_qubit_index; simpl; rewrite shift_wire_index_gt by lia; do 2 f_equal; lia.
                ** intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hr2; rewrite Hspec by assumption; simpl.
                   destruct (qstate_map qs0 r') as [[ow idx]|] eqn:Er0; simpl; [|reflexivity].
                   assert (Hidx_lt : idx < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 r' ow idx Er0).
                   assert (Hidx_ne : idx <> i) by (intro Heq; subst idx; apply Hr1; exact (quantum_map_lookup_unique _ (proj2_sig (projT1 qs0)) r' q ow Env i Er0 Hq0)).
                   unfold shift_qubit_index; simpl; rewrite shift_wire_index_lt; [reflexivity|].
                   unfold shift_wire_index; destruct (i <? idx) eqn:Ecmp; [apply Nat.ltb_lt in Ecmp|apply Nat.ltb_ge in Ecmp]; lia.
          -- (* AQ_AfterMeasA: Alice only sends m, n (no Tau) *)
             destruct Halice_sync as [_ [Ha_c _]]; destruct Ha_c as [->|[->| ->]]; simpl in HA; ss_bad_tau.
        * (* Tau Bob: H b, meas b -> o *)
          destruct bq.
          -- (* BQ_Pre: H b *)
             destruct Hbob_sync as [[[-> ->]|[-> ->]] Hb_lk]; simpl in HB; [ss_bad_tau|].
             destruct (step_unitary_1_amp qs s Bob UH b _ qs' s' r1 Bob (ss_wb (qstate_dim qs0) aq BQ_Pre) HB Hb_lk Hstep)
               as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, e_st, a_st, (B2 b), c_st, (Q_Run aq BQ_AfterH); repeat split;
               try (ss_unf_one Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exists (cc * inv_sqrt2)%C; split; [apply Cmult_neq_0; [exact Hcc|exact inv_sqrt2_neq0]|split; [exact (eq_trans Hdim1 Hdim0)|intro g]].
                pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1.
                rewrite H1, Hdim0, amp_UH by (unfold ss_wb, ss_wc, ss_Nbase; simpl; lia).
                rewrite Hdim0 in Hamp0; rewrite !Hamp0.
                set (wb := ss_wb (qstate_dim qs0) aq BQ_Pre).
                set (wc := ss_wc (qstate_dim qs0) aq BQ_Pre).
                assert (Halice_inv : forall b0,
                  alice_ss_amp (qstate_dim qs0) i (qstate_vec qs0) aq (upd_bit g wb b0) (g wc) =
                  alice_ss_amp (qstate_dim qs0) i (qstate_vec qs0) aq g (g wc)).
                { intro b0; destruct aq; unfold alice_ss_amp, ss_wa, wb, ss_wb, ss_Nbase; simpl; rewrite ?upd_bit_neq by lia.
                  - destruct (Bool.eqb (g (qstate_dim qs0)) (g wc)); [apply amp_ext; intros; apply upd_bit_neq; lia | reflexivity].
                  - destruct (Bool.eqb (g (qstate_dim qs0)) (xorb (g i) (g wc))); [apply amp_ext; intros; apply upd_bit_neq; lia | reflexivity].
                  - f_equal; apply amp_ext; intros k Hk; destruct (Nat.eq_dec k i) as [->|Hkni];
                      [rewrite !upd_bit_eq; reflexivity | rewrite !upd_bit_neq by lia; reflexivity].
                  - f_equal; apply amp_ext; intros k Hk; destruct (Nat.lt_ge_cases k i);
                      [rewrite !ins_bit_lt by lia; apply upd_bit_neq; lia
                      |destruct (Nat.eq_dec k i) as [->|Hkni]; [rewrite !ins_bit_eq; reflexivity | rewrite !ins_bit_gt by lia; apply upd_bit_neq; lia]].
                  - f_equal; apply amp_ext; intros k Hk; destruct (k =? i) eqn:Ek;
                      [reflexivity | apply Nat.eqb_neq in Ek; apply upd_bit_neq; unfold shift_wire_index; destruct (Nat.ltb_spec i k); lia]. }
                rewrite !upd_bit_neq by (unfold wb, wc, ss_wb, ss_wc, ss_Nbase; simpl; lia).
                rewrite !Halice_inv.
                unfold bob_ss_fac;
                  change (ss_wb (qstate_dim qs0) aq BQ_AfterH) with wb;
                  change (ss_wc (qstate_dim qs0) aq BQ_AfterH) with wc;
                  rewrite !upd_bit_eq; destruct (g wb), (g wc); unfold sgn_c; simpl; lca.
             ++ exists a, b, c, o_q, o_a, Bob, o_c; repeat split; try assumption;
                  try (rewrite Hmap1; assumption).
          -- (* BQ_AfterH: meas b -> o *)
             destruct Hbob_sync as [-> [-> Hb_lk]].
             set (wb := ss_wb (qstate_dim qs0) aq BQ_AfterH).
             destruct (step_meas_amp qs s Bob b _ qs' s' r1 Bob wb HB Hb_lk Hstep)
               as [o [rem [Hdim_r [Hdim_r' [cm [_ [Hcm [_ [_ [Hmap' [Hamp' Hunf]]]]]]]]]]].
             eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists s_st, e_st, a_st, (B3 o), c_st, (Q_Run aq (BQ_AfterMeasB o)); repeat split;
               try (ss_unf_one Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exists (cm * cc)%C; split; [apply Cmult_neq_0; [exact Hcm|exact Hcc]|split; [unfold ss_wc, ss_Nbase in *; simpl in *; lia|intro g]].
                pose proof (Hamp' g) as H1; rewrite !amp_transport_state_vector in H1.
                rewrite H1.
                assert (Hmid : amp (qstate_dim qs) (qstate_vec qs) (ins_bit wb o g) = amp (S (ss_wc (qstate_dim qs0) aq BQ_AfterH)) (qstate_vec qs) (ins_bit wb o g))
                  by (unfold amp; f_equal; f_equal; unfold ss_wc, ss_Nbase in *; simpl in *; lia).
                rewrite Hmid; rewrite Hdim0 in Hamp0; rewrite Hamp0.
                assert (Hwc_eq : ins_bit wb o g (ss_wc (qstate_dim qs0) aq BQ_AfterH) = g (ss_wc (qstate_dim qs0) aq (BQ_AfterMeasB o)))
                  by (unfold wb, ss_wc, ss_wb, ss_Nbase; simpl; rewrite ins_bit_gt by lia; f_equal; lia).
                assert (Hbob_eq : bob_ss_fac (qstate_dim qs0) aq BQ_AfterH (ins_bit wb o g) (g (ss_wc (qstate_dim qs0) aq (BQ_AfterMeasB o))) =
                                  bob_ss_fac (qstate_dim qs0) aq (BQ_AfterMeasB o) g (g (ss_wc (qstate_dim qs0) aq (BQ_AfterMeasB o)))).
                { unfold bob_ss_fac, wb, ss_wb, ss_Nbase; simpl; rewrite ins_bit_eq; reflexivity. }
                assert (Halice_eq : alice_ss_amp (qstate_dim qs0) i (qstate_vec qs0) aq (ins_bit wb o g) (g (ss_wc (qstate_dim qs0) aq (BQ_AfterMeasB o))) =
                                    alice_ss_amp (qstate_dim qs0) i (qstate_vec qs0) aq g (g (ss_wc (qstate_dim qs0) aq (BQ_AfterMeasB o)))).
                { destruct aq; unfold alice_ss_amp, ss_wa, wb, ss_wb, ss_Nbase; simpl; rewrite ?ins_bit_lt by lia.
                  - destruct (Bool.eqb (g (qstate_dim qs0)) _); [apply amp_ext; intros; apply ins_bit_lt; lia | reflexivity].
                  - destruct (Bool.eqb (g (qstate_dim qs0)) _); [apply amp_ext; intros; apply ins_bit_lt; lia | reflexivity].
                  - f_equal; apply amp_ext; intros k Hk; destruct (Nat.eq_dec k i) as [->|Hkni];
                      [rewrite !upd_bit_eq; reflexivity | rewrite !upd_bit_neq by lia; rewrite ins_bit_lt by lia; reflexivity].
                  - f_equal; apply amp_ext; intros k Hk; destruct (Nat.lt_ge_cases k i);
                      [rewrite !ins_bit_lt by lia; reflexivity
                      |destruct (Nat.eq_dec k i) as [->|Hkni]; [rewrite !ins_bit_eq; reflexivity | rewrite (ins_bit_gt i _ (ins_bit wb o g) k ltac:(lia)), (ins_bit_gt i _ g k ltac:(lia)); apply ins_bit_lt; unfold wb, ss_wb, ss_Nbase; simpl; lia]].
                  - f_equal; apply amp_ext; intros k Hk; destruct (k =? i) eqn:Ek;
                      [reflexivity | apply Nat.eqb_neq in Ek; apply ins_bit_lt; unfold shift_wire_index; destruct (Nat.ltb_spec i k); lia]. }
                rewrite Hwc_eq, Hbob_eq, Halice_eq; lca.
             ++ exists a, b, c, o_q, o_a, Bob, o_c; repeat split; try assumption.
                ** destruct aq.
                   - destruct Halice_sync as [Ha_c [Hq_l Ha_l]]; split; [exact Ha_c|split; [rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Hq_l; unfold shift_qubit_index; simpl; rewrite shift_wire_index_lt by (unfold wb, ss_wb, ss_Nbase; simpl; lia); reflexivity | rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Ha_l; unfold ss_wa, wb, ss_wb, ss_Nbase, shift_qubit_index; simpl; rewrite shift_wire_index_lt by lia; reflexivity]].
                   - destruct Halice_sync as [Ha1 [Ha2 [Ha3 [Ha4 [Hq_l Ha_l]]]]]; repeat split; try assumption; [rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Hq_l; unfold shift_qubit_index; simpl; rewrite shift_wire_index_lt by (unfold wb, ss_wb, ss_Nbase; simpl; lia); reflexivity | rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Ha_l; unfold ss_wa, wb, ss_wb, ss_Nbase, shift_qubit_index; simpl; rewrite shift_wire_index_lt by lia; reflexivity].
                   - destruct Halice_sync as [Ha1 [Ha2 [Ha3 [Ha4 [Hq_l Ha_l]]]]]; repeat split; try assumption; [rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Hq_l; unfold shift_qubit_index; simpl; rewrite shift_wire_index_lt by (unfold wb, ss_wb, ss_Nbase; simpl; lia); reflexivity | rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Ha_l; unfold ss_wa, wb, ss_wb, ss_Nbase, shift_qubit_index; simpl; rewrite shift_wire_index_lt by lia; reflexivity].
                   - destruct Halice_sync as [Ha1 [Ha2 [Ha3 [Hq_l Ha_l]]]]; repeat split; try assumption; [rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Hq_l; reflexivity | rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Ha_l; unfold ss_wa, wb, ss_wb, ss_Nbase, shift_qubit_index; simpl; rewrite shift_wire_index_lt by lia; reflexivity].
                   - destruct Halice_sync as [Ha1 [Ha2 [Hq_l Ha_l]]]; repeat split; try assumption; [rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Hq_l; reflexivity | rewrite Hmap', remove_and_reindex_lookup_neq by congruence; rewrite Ha_l; reflexivity].
                ** left; reflexivity.
                ** rewrite Hmap', remove_and_reindex_lookup_eq; reflexivity.
                ** rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by congruence; rewrite Hc_lk; unfold wb, ss_wb, ss_wc, ss_Nbase, shift_qubit_index; simpl; rewrite shift_wire_index_gt by lia; do 2 f_equal; lia.
                ** intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hmap'; rewrite remove_and_reindex_lookup_neq by exact Hr3; rewrite Hspec by assumption.
                   destruct (aq_alive_q aq) eqn:Eal; simpl.
                   --- destruct (qstate_map qs0 r') as [[ow idx]|] eqn:Er0; simpl; [|reflexivity].
                       assert (Hidx_lt : idx < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 r' ow idx Er0).
                       unfold shift_qubit_index; simpl; rewrite shift_wire_index_lt; [reflexivity|unfold wb, ss_wb, ss_Nbase; rewrite Eal; simpl; lia].
                   --- destruct (qstate_map qs0 r') as [[ow idx]|] eqn:Er0; simpl; [|reflexivity].
                       assert (Hidx_lt : idx < qstate_dim qs0) by exact (quantum_map_lookup_lt qs0 r' ow idx Er0).
                       assert (Hidx_ne : idx <> i) by (intro Heq; subst idx; apply Hr1; exact (quantum_map_lookup_unique _ (proj2_sig (projT1 qs0)) r' q ow Env i Er0 Hq0)).
                       unfold shift_qubit_index; simpl; rewrite shift_wire_index_lt; [reflexivity|unfold wb, ss_wb, ss_Nbase; rewrite Eal; simpl; unfold shift_wire_index; destruct (i <? idx) eqn:Ec; [apply Nat.ltb_lt in Ec|apply Nat.ltb_ge in Ec]; lia].
          -- (* BQ_AfterMeasB: Bob only sends o *)
             destruct Hbob_sync as [[->| ->] _]; simpl in HB; ss_bad_tau.
        * (* Charlie has no Tau in C0..C3 *)
          destruct Hchar_sync as [[-> _]|[[-> _]|[? [? [_ [_ [[-> _]|[-> _]]]]]]]]; simpl in HC; ss_bad_tau.
      + (* Transmit in Q_Run *)
        destruct Hact as [[->|[->|[->|[->| ->]]]] [->|[->|[->|[->| ->]]]]];
          try solve [match type of Hstep with
            | step _ (Transmit ?p1 ?p2 _ _) _ _ =>
                let dp p :=
                  match p with
                  | Source => try (destruct s_st)
                  | Env => try (destruct e_st)
                  | Alice => try (destruct a_st)
                  | Bob => try (destruct b_st)
                  | Charlie => try (destruct Hchar_sync as [[-> _]|[[-> _]|[? [? [_ [_ [[-> _]|[-> _]]]]]]]])
                  end in
                dp p1; dp p2; simpl in HS, HE, HA, HB, HC; ss_bad_tx Hnr
            end].
        * (* Source -> Alice (a) *)
          destruct Hsrc_sync as [[-> [-> [-> ->]]]|[[-> _]|[[-> _]|[-> _]]]]; simpl in HS; try ss_bad_tx Hnr.
          destruct aq;
            [ destruct Halice_sync as [Ha_c [Hq_lk Ha_lk]]
            | destruct Halice_sync as [-> _]; simpl in HA; ss_bad_tx Hnr
            | destruct Halice_sync as [-> _]; simpl in HA; ss_bad_tx Hnr
            | destruct Halice_sync as [-> _]; simpl in HA; ss_bad_tx Hnr
            | destruct Halice_sync as [_ [[->|[->| ->]] _]]; simpl in HA; ss_bad_tx Hnr ].
          destruct Ha_c as [[-> [-> ->]]|[[-> [-> ->]]|[-> _]]]; simpl in HA; try ss_bad_tx Hnr.
          destruct (step_comm_Q_val qs s Source Alice l SS.l_GHZ v a qs' s' r1 _ _ HS HA Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Ha' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite Ha_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S7 a b c), E1, (A2 a), b_st, c_st, (Q_Run AQ_Pre bq); repeat split;
            try (ss_unf_two Source Alice Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists a, b, c, Alice, Alice, Source, Source; repeat split; try assumption.
             ++ right; left; auto.
             ++ right; right; auto.
             ++ rewrite Hneq1 by congruence; exact Hq_lk.
             ++ destruct bq;
                  [destruct Hbob_sync as [? Hbl]; split; [assumption|rewrite Hneq1 by congruence; exact Hbl]
                  |destruct Hbob_sync as [? [? Hbl]]; repeat split; try assumption; rewrite Hneq1 by congruence; exact Hbl
                  |destruct Hbob_sync as [? Hbl]; split; [assumption|rewrite Hneq1 by congruence; exact Hbl]].
             ++ destruct Hchar_sync as [[-> [_ [_ ?]]]|[[-> [Hbad _]]|[? [? [Hbad _]]]]]; [left; auto|discriminate|discriminate].
             ++ rewrite Hneq1 by congruence; exact Hc_lk.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Source -> Bob (b) *)
          destruct Hsrc_sync as [[-> _]|[[-> [-> [-> ->]]]|[[-> _]|[-> _]]]]; simpl in HS; try ss_bad_tx Hnr.
          destruct bq;
            [ destruct Hbob_sync as [[[-> _]|[-> _]] Hb_lk]
            | destruct Hbob_sync as [-> _]; simpl in HB; ss_bad_tx Hnr
            | destruct Hbob_sync as [[->| ->] _]; simpl in HB; ss_bad_tx Hnr ]; simpl in HB; try ss_bad_tx Hnr.
          destruct (step_comm_Q_val qs s Source Bob l SS.l_GHZ v b qs' s' r1 _ _ HS HB Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hb' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite Hb_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists (S8 a b c), e_st, a_st, (B1 b), c_st, (Q_Run aq BQ_Pre); repeat split;
            try (ss_unf_two Source Bob Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists a, b, c, o_q, Alice, Bob, Source; repeat split; try assumption.
             ++ right; right; left; auto.
             ++ destruct aq;
                  [destruct Halice_sync as [? [Hq_l Ha_l]]; split; [assumption|split; rewrite Hneq1 by congruence; assumption]
                  |destruct Halice_sync as [? [? [? [? [Hq_l Ha_l]]]]]; repeat split; try assumption; rewrite Hneq1 by congruence; assumption
                  |destruct Halice_sync as [? [? [? [? [Hq_l Ha_l]]]]]; repeat split; try assumption; rewrite Hneq1 by congruence; assumption
                  |destruct Halice_sync as [? [? [? [Hq_l Ha_l]]]]; repeat split; try assumption; rewrite Hneq1 by congruence; assumption
                  |destruct Halice_sync as [? [? [Hq_l Ha_l]]]; repeat split; try assumption; rewrite Hneq1 by congruence; assumption].
             ++ right; auto.
             ++ rewrite Hneq1 by congruence; exact Hc_lk.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Source -> Charlie (c) *)
          destruct Hsrc_sync as [[-> _]|[[-> _]|[[-> [-> [-> ->]]]|[-> _]]]]; simpl in HS; try ss_bad_tx Hnr.
          destruct Hchar_sync as [[-> [_ [Ha_ok Hb_ok]]]|[[-> [Hbad _]]|[? [? [_ [Hbad _]]]]]];
            try (simpl in HC; ss_bad_tx Hnr); try discriminate.
          destruct (step_comm_Q_val qs s Source Charlie l SS.l_GHZ v c qs' s' r1 _ _ HS HC Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hc' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite Hc_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists S9, e_st, a_st, b_st, (C1 c), (Q_Run aq bq); repeat split;
            try (ss_unf_two Source Charlie Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists a, b, c, o_q, Alice, Bob, Charlie; repeat split; try assumption.
             ++ right; right; right; auto.
             ++ destruct aq;
                  [destruct Halice_sync as [? [Hq_l Ha_l]]; split; [assumption|split; rewrite Hneq1 by congruence; assumption]
                  |destruct Halice_sync as [? [? [? [? [Hq_l Ha_l]]]]]; repeat split; try assumption; rewrite Hneq1 by congruence; assumption
                  |destruct Halice_sync as [? [? [? [? [Hq_l Ha_l]]]]]; repeat split; try assumption; rewrite Hneq1 by congruence; assumption
                  |destruct Halice_sync as [? [? [? [Hq_l Ha_l]]]]; repeat split; try assumption; rewrite Hneq1 by congruence; assumption
                  |destruct Halice_sync as [? [? [Hq_l Ha_l]]]; repeat split; try assumption; rewrite Hneq1 by congruence; assumption].
             ++ destruct bq;
                  [destruct Hbob_sync as [? Hbl]; split; [assumption|rewrite Hneq1 by congruence; exact Hbl]
                  |destruct Hbob_sync as [? [? Hbl]]; repeat split; try assumption; rewrite Hneq1 by congruence; exact Hbl
                  |destruct Hbob_sync as [? Hbl]; split; [assumption|rewrite Hneq1 by congruence; exact Hbl]].
             ++ right; left; auto.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Env -> Alice (q) *)
          destruct aq;
            [ destruct Halice_sync as [Ha_c [Hq_lk Ha_lk]]
            | destruct Halice_sync as [_ [-> _]]; simpl in HE; ss_bad_tx Hnr
            | destruct Halice_sync as [_ [-> _]]; simpl in HE; ss_bad_tx Hnr
            | destruct Halice_sync as [_ [-> _]]; simpl in HE; ss_bad_tx Hnr
            | destruct Halice_sync as [-> _]; simpl in HE; ss_bad_tx Hnr ].
          destruct Ha_c as [[-> [-> ->]]|[[-> [-> ->]]|[-> [-> [-> ->]]]]]; simpl in HE, HA; try ss_bad_tx Hnr.
          destruct (step_comm_Q_val qs s Env Alice l SS.l_Env_A v q qs' s' r1 _ _ HE HA Hstep)
            as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hq' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q.
          rewrite Hq_lk in Hlk; inversion Hlk; subst old idx.
          eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
          exists s_st, E1, A1, b_st, c_st, (Q_Run AQ_Pre bq); repeat split;
            try (ss_unf_two Env Alice Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [lia|intro g]].
             pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
          -- exists a, b, c, Alice, o_a, o_b, o_c; repeat split; try assumption.
             ++ right; left; auto.
             ++ rewrite Hneq1 by congruence; exact Ha_lk.
             ++ destruct bq;
                  [destruct Hbob_sync as [? Hbl]; split; [assumption|rewrite Hneq1 by congruence; exact Hbl]
                  |destruct Hbob_sync as [? [? Hbl]]; repeat split; try assumption; rewrite Hneq1 by congruence; exact Hbl
                  |destruct Hbob_sync as [? Hbl]; split; [assumption|rewrite Hneq1 by congruence; exact Hbl]].
             ++ destruct Hchar_sync as [[-> [-> [_ ?]]]|[[-> [-> [_ ?]]]|[? [? [Hbad _]]]]]; [left; auto|right; left; auto|discriminate].
             ++ rewrite Hneq1 by congruence; exact Hc_lk.
             ++ intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
        * (* Alice -> Charlie (m or n) *)
          destruct aq;
            [ destruct Halice_sync as [[[-> _]|[[-> _]|[-> _]]] _]; simpl in HA; ss_bad_tx Hnr
            | destruct Halice_sync as [-> _]; simpl in HA; ss_bad_tx Hnr
            | destruct Halice_sync as [-> _]; simpl in HA; ss_bad_tx Hnr
            | destruct Halice_sync as [-> _]; simpl in HA; ss_bad_tx Hnr
            | destruct Halice_sync as [-> [Ha_c Hq_a]] ].
          destruct Ha_c as [->|[->| ->]]; simpl in HA; [| |ss_bad_tx Hnr].
          -- (* A6 m n -> C1 c (send m) *)
             destruct Hchar_sync as [[-> _]|[[-> [-> [_ Hb_ok]]]|[? [? [_ [_ [[-> [Hbad _]]|[-> [Hbad _]]]]]]]]];
               simpl in HC; try ss_bad_tx Hnr; try discriminate.
             destruct (step_comm_C_val qs s Alice Charlie l SS.l_m v (Primitives.Bool m) qs' s' r1 _ _
               ltac:(intros ? Heq; discriminate) HA HC Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
             simpl in Hnth; inversion Hnth; subst Q qs'.
             eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists s_st, E1, (A7 n), b_st, (C2 c m), (Q_Run (AQ_AfterMeasA m n) bq); repeat split;
               try (ss_unf_two Alice Charlie Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [exact Hdim0|exact Hamp0]].
             ++ exists a, b, c, o_q, o_a, o_b, Charlie; repeat split; try assumption.
                ** right; left; reflexivity.
                ** exact (proj1 Hq_a).
                ** exact (proj2 Hq_a).
                ** right; right; exists m, n; repeat split; auto; left; repeat split; try reflexivity; exact Hb_ok.
          -- (* A7 n -> C2 c m (send n) *)
             destruct Hchar_sync as [[-> [_ [Hbad _]]]|[[-> [_ [Hbad _]]]|[m0 [n0 [Heq_aq [-> [[-> [Ha7 Hb_ok]]|[-> [Hbad _]]]]]]]]];
               try contradiction; try discriminate.
             inversion Heq_aq; subst m n; clear Ha7.
             destruct (step_comm_C_val qs s Alice Charlie l SS.l_n v (Primitives.Bool n0) qs' s' r1 _ _
               ltac:(intros ? Heq; discriminate) HA HC Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
             simpl in Hnth; inversion Hnth; subst Q qs'.
             eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
             exists s_st, E1, A8, b_st, (C3 c m0 n0), (Q_Run (AQ_AfterMeasA m0 n0) bq); repeat split;
               try (ss_unf_two Alice Charlie Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exists cc; split; [exact Hcc|split; [exact Hdim0|exact Hamp0]].
             ++ exists a, b, c, o_q, o_a, o_b, Charlie; repeat split; try assumption.
                ** right; right; reflexivity.
                ** exact (proj1 Hq_a).
                ** exact (proj2 Hq_a).
                ** right; right; exists m0, n0; repeat split; auto.
        * (* Bob -> Charlie (o): enters Q_Charlie m n o nil! *)
          destruct bq;
            [ destruct Hbob_sync as [[[-> _]|[-> _]] _]; simpl in HB; ss_bad_tx Hnr
            | destruct Hbob_sync as [-> _]; simpl in HB; ss_bad_tx Hnr
            | destruct Hbob_sync as [[->| ->] Hb_none] ]; simpl in HB; [|ss_bad_tx Hnr].
          destruct Hchar_sync as [[-> _]|[[-> _]|[m [n [-> [-> [[-> _]|[-> [-> _]]]]]]]]];
            simpl in HC; try ss_bad_tx Hnr.
          destruct Hsrc_sync as [[_ [_ [_ Hc_bad]]]|[[_ [_ [_ Hc_bad]]]|[[_ [_ [_ Hc_bad]]]|[-> _]]]];
            try discriminate.
          destruct Halice_sync as [-> [_ [Hq_none Ha_none]]].
          destruct (step_comm_C_val qs s Bob Charlie l SS.l_o v (Primitives.Bool o) qs' s' r1 _ _
            ltac:(intros ? Heq; discriminate) HB HC Hstep) as [Q [-> [-> [_ [Hnth [Hunf [Hqs' _]]]]]]].
          simpl in Hnth; inversion Hnth; subst Q qs'.
          eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists S9, E1, A8, B4, (C_if_o c m n o), (Q_Charlie m n o nil); repeat split;
            try (ss_unf_two Bob Charlie Hunf Hnr; try exact HS; try exact HE; try exact HA).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [unfold ss_wc, ss_Nbase in Hdim0; simpl in Hdim0; lia|intro g]].
             rewrite Hamp0.
             unfold bob_ss_fac, alice_ss_amp, ss_wc, ss_Nbase; simpl.
             replace (qstate_dim qs0 - 1 + 0 + 0) with (qstate_dim qs0 - 1) by lia.
             lca.
          -- exists a, b, c, (ss_ops m n o); repeat split; try assumption.
             ++ left; auto.
             ++ unfold ss_wc, ss_Nbase in Hc_lk; simpl in Hc_lk; replace (qstate_dim qs0 - 1 + 0 + 0) with (qstate_dim qs0 - 1) in Hc_lk by lia; exact Hc_lk.
    - (* Q_Charlie m n o done *)
      destruct Hst as [a [b [c [rem [Ha0 [Hb0 [Hc0 [Haq [Hbq [Hcq [Hab [Hac [Hbc [-> [-> [-> [-> [Hc_pos [Hq_n [Ha_n [Hb_n [Hc_lk Hspec]]]]]]]]]]]]]]]]]]]]]].
      destruct Hqamp as [cc [Hcc [Hdim0 Hamp0]]].
      destruct act as [pt|p1 p2 l v]; [|destruct Hact as [[->|[->|[->|[->| ->]]]] [->|[->|[->|[->| ->]]]]]; simpl in HS, HE, HA, HB, HC; try (destruct Hc_pos as [[-> _]|[[-> _]|[[-> _]|[after [-> [Hrne _]]]]]]; [| | | destruct rem as [|op_r rem_r]; [contradiction | destruct op_r]]; simpl in HC); ss_bad_tx Hnr].
      destruct Hact as [->|[->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB, HC; try ss_bad_tau.
      destruct Hc_pos as [[-> [-> ->]]|[[-> [-> ->]]|[[-> [-> ->]]|[after [-> [Hrne Hafter]]]]]].
      + (* C_if_o *)
        simpl in HC; destruct (step_inv_If qs s Charlie _ _ _ qs' s' r1 HC Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
          simpl in Hev; inversion Hev; subst o_val qs'.
        * eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists S9, E1, A8, B4, (C_if_m c m_val n_val false), (Q_Charlie m_val n_val false nil); repeat split;
            try (ss_unf_one Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [exact Hdim0|exact Hamp0]].
          -- exists a, b, c, (z_ops m_val ++ x_ops n_val); repeat split; try assumption.
             right; left; auto.
        * eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists S9, E1, A8, B4, (C_u1 c m_val n_val true nil (OpS :: OpS :: nil) 0), (Q_Charlie m_val n_val true nil); repeat split;
            try (ss_unf_one Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [exact Hdim0|exact Hamp0]].
          -- exists a, b, c, (OpS :: OpS :: nil); repeat split; try assumption.
             right; right; right; exists 0; split; [reflexivity | split; [discriminate | left; repeat split; reflexivity]].
      + (* C_if_m *)
        simpl in HC; destruct (step_inv_If qs s Charlie _ _ _ qs' s' r1 HC Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
          simpl in Hev; inversion Hev; subst m_val qs'.
        * eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists S9, E1, A8, B4, (C_if_n c false n_val o_val), (Q_Charlie false n_val o_val (z_ops o_val)); repeat split;
            try (ss_unf_one Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [exact Hdim0|exact Hamp0]].
          -- exists a, b, c, (x_ops n_val); repeat split; try assumption.
             right; right; left; rewrite app_nil_r; auto.
        * eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists S9, E1, A8, B4, (C_u1 c true n_val o_val (z_ops o_val) (OpS :: OpS :: nil) 1), (Q_Charlie true n_val o_val (z_ops o_val)); repeat split;
            try (ss_unf_one Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [exact Hdim0|exact Hamp0]].
          -- exists a, b, c, (OpS :: OpS :: nil); repeat split; try assumption.
             right; right; right; exists 1; split; [reflexivity | split; [discriminate | right; left; split; reflexivity]].
      + (* C_if_n *)
        simpl in HC; destruct (step_inv_If qs s Charlie _ _ _ qs' s' r1 HC Hstep) as [[[Hev Hunf]|[Hev Hunf]] [Hqs' _]];
          simpl in Hev; inversion Hev; subst n_val qs'.
        * eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists S9, E1, A8, B4, (C_send c), Q_Done; repeat split;
            try (ss_unf_one Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- destruct (ss_ops_spec m_val false o_val) as [cp [Hcp Hpspec]].
             exists (cc * cp)%C; split; [apply Cmult_neq_0; [exact Hcc|exact Hcp]|split; [exact Hdim0|intro g]].
             rewrite Hamp0.
             replace (z_ops o_val ++ z_ops m_val) with (ss_ops m_val false o_val) by (unfold ss_ops; simpl; rewrite app_nil_r; reflexivity).
             rewrite (Hpspec (fun b0 => amp (qstate_dim qs0) (qstate_vec qs0) (fun w => if w =? i then b0 else g (shift_wire_index i w))) (g (qstate_dim qs0 - 1))).
             rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (fun w => if w =? i then g (qstate_dim qs0 - 1) else g (shift_wire_index i w)) (fun w => g (ss_dst i (qstate_dim qs0) w)))
               by (intros; unfold ss_dst; destruct (k =? i); reflexivity).
             lca.
          -- exists a, b, c; repeat split; try assumption.
             left; auto.
        * eapply IH with (qs := qs) (s := s'); [|exact Htail|exact Hfin].
          exists S9, E1, A8, B4, (C_u1 c m_val true o_val (z_ops o_val ++ z_ops m_val) (OpH :: OpS :: OpS :: OpH :: nil) 2), (Q_Charlie m_val true o_val (z_ops o_val ++ z_ops m_val)); repeat split;
            try (ss_unf_one Hunf Hnr).
          -- ss_none Hstep Hnone.
          -- exists cc; split; [exact Hcc|split; [exact Hdim0|exact Hamp0]].
          -- exists a, b, c, (OpH :: OpS :: OpS :: OpH :: nil); repeat split; try assumption.
             right; right; right; exists 2; split; [reflexivity | split; [discriminate | right; right; split; [reflexivity | unfold ss_ops, x_ops; rewrite <- app_assoc; reflexivity]]].
      + (* C_u1: step one micro-gate op in rem *)
        destruct rem as [|op rem'].
        * contradiction.
        * (* rem = op :: rem': execute single micro-gate *)
          assert (Hstep_u : exists (Hdim1 : qstate_dim qs' = qstate_dim qs),
            qstate_map qs' = qstate_map qs /\
            (forall g, amp (qstate_dim qs) (transport_state_vector Hdim1 (qstate_vec qs')) g =
               amp (qstate_dim qs)
                 (uc_eval (match op with
                           | OpH => @SQIR.H (qstate_dim qs) (qstate_dim qs0 - 1)
                           | OpS => @SQIR.P (qstate_dim qs) (qstate_dim qs0 - 1)
                           | OpT => @SQIR.T (qstate_dim qs) (qstate_dim qs0 - 1)
                           end) × qstate_vec qs) g) /\
            unfoldM (insert s Charlie (run_u1 rem' c (charlie_cont c m_val n_val o_val after))) s').
          { destruct op; simpl in HC;
            destruct (step_unitary_1_amp qs s Charlie _ c _ qs' s' r1 Charlie (qstate_dim qs0 - 1) HC Hc_lk Hstep)
              as [Hdim1 [_ [Hmap1 [Hamp1 [Hunf _]]]]];
            exists Hdim1; repeat split; assumption. }
          destruct Hstep_u as [Hdim1 [Hmap1 [Hamp1 Hunf]]].
          assert (Hnew_qamp : ss_qamp (qstate_dim qs0) i (qstate_vec qs0) (Q_Charlie m_val n_val o_val (done ++ op :: nil)) (qstate_dim qs') (qstate_vec qs')).
          { exists cc; split; [exact Hcc|split; [lia|intro g]].
            pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1, Hdim0.
            set (F := fun x : bool => (sgn_c (o_val && x) * sgn_c (m_val && xorb n_val x) *
              amp (qstate_dim qs0) (qstate_vec qs0) (fun w => if w =? i then xorb n_val x else g (shift_wire_index i w)))%C).
            assert (Hinv_rest : forall b0 w, w < qstate_dim qs0 -> w <> i ->
              upd_bit g (qstate_dim qs0 - 1) b0 (shift_wire_index i w) = g (shift_wire_index i w)).
            { intros; apply upd_bit_neq; unfold shift_wire_index; destruct (i <? w) eqn:Ec; [apply Nat.ltb_lt in Ec|apply Nat.ltb_ge in Ec]; lia. }
            assert (HF_upd : forall b0,
              eval_u1_fn done (fun x => (sgn_c (o_val && x) * sgn_c (m_val && xorb n_val x) *
                amp (qstate_dim qs0) (qstate_vec qs0) (fun w => if w =? i then xorb n_val x else upd_bit g (qstate_dim qs0 - 1) b0 (shift_wire_index i w)))%C) b0 =
              eval_u1_fn done F b0).
            { intro b0; apply eval_u1_fn_ext; intro x; unfold F; f_equal; apply amp_ext; intros w Hw; destruct (w =? i) eqn:Ew; [reflexivity|apply Nat.eqb_neq in Ew; exact (Hinv_rest b0 w Hw Ew)]. }
            rewrite eval_u1_fn_app.
            rewrite Hdim0 in Hamp0; destruct op; simpl; [rewrite amp_UH by lia; rewrite !Hamp0, !upd_bit_eq, !HF_upd; unfold apply_u1_fn, F; destruct (g (qstate_dim qs0 - 1)); lca|rewrite amp_US by lia; rewrite Hamp0; unfold apply_u1_fn, F; destruct (g (qstate_dim qs0 - 1)); lca|rewrite amp_UT by lia; rewrite Hamp0; unfold apply_u1_fn, F; destruct (g (qstate_dim qs0 - 1)); lca]. }
          (* Note: if rem' = nil and after = 2, transition directly to C_send c / Q_Done! *)
          destruct rem' as [|op2 rem2]; [destruct Hafter as [[-> [Hdn _]]|[[-> Hdn]|[-> Hdn]]]|].
          -- eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists S9, E1, A8, B4, (C_if_m c m_val n_val o_val), (Q_Charlie m_val n_val o_val (done ++ op :: nil)); repeat split;
               try (ss_unf_one Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exact Hnew_qamp.
             ++ exists a, b, c, (z_ops m_val ++ x_ops n_val); repeat split; try assumption;
                  try (rewrite Hmap1; assumption).
                ** right; left; split; [reflexivity|split; [exact Hdn|reflexivity]].
          -- eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists S9, E1, A8, B4, (C_if_n c m_val n_val o_val), (Q_Charlie m_val n_val o_val (done ++ op :: nil)); repeat split;
               try (ss_unf_one Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ exact Hnew_qamp.
             ++ exists a, b, c, (x_ops n_val); repeat split; try assumption;
                  try (rewrite Hmap1; assumption).
                ** right; right; left; split; [reflexivity|split; [exact Hdn|reflexivity]].
          -- eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists S9, E1, A8, B4, (C_send c), Q_Done; repeat split;
               try (ss_unf_one Hunf Hnr).
             ++ ss_none Hstep Hnone.
             ++ destruct Hnew_qamp as [c0 [Hcc0 [Hd0 Hamp_new]]].
                destruct (ss_ops_spec m_val n_val o_val) as [cp [Hcp Hpspec]].
                exists (c0 * cp)%C; split; [apply Cmult_neq_0; [exact Hcc0|exact Hcp]|split; [exact Hd0|intro g]].
                rewrite Hamp_new, Hdn.
                rewrite (Hpspec (fun b0 => amp (qstate_dim qs0) (qstate_vec qs0) (fun w => if w =? i then b0 else g (shift_wire_index i w))) (g (qstate_dim qs0 - 1))).
                rewrite (amp_ext (qstate_dim qs0) (qstate_vec qs0) (fun w => if w =? i then g (qstate_dim qs0 - 1) else g (shift_wire_index i w)) (fun w => g (ss_dst i (qstate_dim qs0) w))) by (intros; unfold ss_dst; destruct (k =? i); reflexivity); lca.
             ++ exists a, b, c; repeat split; try assumption; try (rewrite Hmap1; assumption).
                ** left; repeat split; try reflexivity; rewrite Hmap1; exact Hc_lk.
          -- eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
             exists S9, E1, A8, B4, (C_u1 c m_val n_val o_val (done ++ op :: nil) (op2 :: rem2) after), (Q_Charlie m_val n_val o_val (done ++ op :: nil)); repeat split;
               try (rewrite (unfoldM_insert_nonrec_eq _ _ _ _ Hunf Hnr (ltac:(destruct op2; simpl; discriminate)));
                    repeat (rewrite insert_neq by discriminate); try rewrite insert_eq; try reflexivity; try assumption).
             ++ ss_none Hstep Hnone.
             ++ exact Hnew_qamp.
             ++ exists a, b, c, (op2 :: rem2); repeat split; try assumption; try (rewrite Hmap1; assumption).
                ** right; right; right; exists after; split; [reflexivity | split; [discriminate | rewrite <- app_assoc; exact Hafter]].
    - (* Q_Done *)
      destruct Hst as [a [b [c [Ha0 [Hb0 [Hc0 [Haq [Hbq [Hcq [Hab [Hac [Hbc [-> [-> [-> [Hce [Hq_n [Ha_n [Hb_n Hspec]]]]]]]]]]]]]]]]]]].
      destruct Hqamp as [cc [Hcc [Hdim0 Hamp0]]].
      destruct Hce as [[-> [-> Hc_lk]]|[-> [-> Hc_lk]]].
      + destruct act as [pt|p1 p2 l v]; [destruct Hact as [->|[->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB, HC; ss_bad_tau|].
        destruct Hact as [[->|[->|[->|[->| ->]]]] [->|[->|[->|[->| ->]]]]]; simpl in HS, HE, HA, HB, HC; try ss_bad_tx Hnr.
        destruct (step_comm_Q_val qs s Charlie Env l SS.l_c v c qs' s' r1 _ _ HC HE Hstep)
          as [Q [old [idx [Hdim1 [-> [-> [_ [Hlk [Hnth [Hc' [Hneq1 [Hamp1 [Hunf _]]]]]]]]]]]]].
        simpl in Hnth; inversion Hnth; subst Q.
        rewrite Hc_lk in Hlk; inversion Hlk; subst old idx.
        eapply IH with (qs := qs') (s := s'); [|exact Htail|exact Hfin].
        exists S9, (E2 c), A8, B4, C_done, Q_Done; repeat split;
          try (ss_unf_two Charlie Env Hunf Hnr).
        * ss_none Hstep Hnone.
        * exists cc; split; [exact Hcc|split; [lia|intro g]].
          pose proof (Hamp1 g) as H1; rewrite amp_transport_state_vector in H1; rewrite H1; exact (Hamp0 g).
        * exists a, b, c; repeat split; try assumption.
          -- right; auto.
          -- rewrite Hneq1 by congruence; exact Hq_n.
          -- rewrite Hneq1 by congruence; exact Ha_n.
          -- rewrite Hneq1 by congruence; exact Hb_n.
          -- intros r' Hr1 Hr2 Hr3 Hr4; rewrite Hneq1 by congruence; exact (Hspec r' Hr1 Hr2 Hr3 Hr4).
      + destruct act as [pt|p1 p2 l v]; [destruct Hact as [->|[->|[->|[->| ->]]]]; simpl in HS, HE, HA, HB, HC; ss_bad_tau|].
        destruct Hact as [[->|[->|[->|[->| ->]]]] [->|[->|[->|[->| ->]]]]]; simpl in HS, HE, HA, HB, HC; ss_bad_tx Hnr.
Qed.

Theorem SecretSharing_correct : SecretSharing_correct_spec.
Proof.
  intros starting_qstate end_state q i actions pi Hms Hfin Hq0.
  eapply ss_inv_step; [exact Hq0| |exact Hms|exact Hfin].
  exists S0, E0, A0, B0, C0, (Q_Prep S0).
  split; [unfold SS.secret_sharing; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [unfold SS.secret_sharing; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [unfold SS.secret_sharing; rewrite insert_eq; reflexivity|].
  split; [unfold SS.secret_sharing; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [unfold SS.secret_sharing; repeat rewrite insert_neq by discriminate; rewrite insert_eq; reflexivity|].
  split; [intros pt H1 H2 H3 H4 H5; unfold SS.secret_sharing; repeat rewrite insert_neq by congruence; reflexivity|].
  split.
  - exists Complex.C1; split; [exact C1_neq_C0|split; [reflexivity|intro g; lca]].
  - split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [left; repeat split; exact Hq0 | intros; reflexivity]]]].
Qed.
