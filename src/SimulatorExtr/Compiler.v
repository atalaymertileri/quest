Require Import SST session.
Require Import Automation header Primitives Process.
Require Import QuantumTeleportation.
Require Import Nat List String DecimalString DecimalNat.

Import ListNotations StringSyntax.
Open Scope string_scope.

Parameter qr_to_string : qubit_reference -> string.
Definition newline := String (Ascii.ascii_of_nat 10) EmptyString.
Definition tab := String (Ascii.ascii_of_nat 9) EmptyString.
Definition quotation_mark := String (Ascii.ascii_of_nat 34) EmptyString.

Fixpoint is_in (n: nat) (e: expression) : bool := 
match e with
| Val v => false
| Var x => Nat.eqb n x
| Op o le => fold_right orb false (map (is_in n) le) 
end.

Fixpoint is_var_used (n: nat) (pr: process) : bool :=
match pr with
| p_end le => fold_left orb (map (is_in n) le) false
| p_rec pr => is_var_used n pr
| p_send _ _ e pr => is_in n e || is_var_used n pr
| p_recv _ lPr => fold_left orb (to_list (smap (is_var_used (S n)) lPr)) false
| p_newq pr => is_var_used (S n) pr
| p_unitary _ _ le pr => fold_left orb (map (is_in n) le) false || is_var_used n pr
| p_measure e pr => is_in n e || is_var_used (S n) pr
| p_ite e pr1 pr0 => is_in n e || is_var_used n pr1 || is_var_used n pr0
| p_var _ le => fold_left orb (map (is_in n) le) false
end.

(* Untyped fallback heuristic for deciding whether variable [n] is a qubit.
   When a local session type [ltt] is available (via [process_to_squid_typed] /
   [session_to_squid_typed]), the exact sort from [ltt_recv] is used instead.
   For [p_send _ _ e pr], qubits are linear and cannot be used after sending,
   so if [n] appears both in [e] and in [pr] it must be classical. *)
Fixpoint is_quantum_var (n: nat) (pr: process) : bool :=
match pr with
| p_end le => fold_left orb (map (is_in n) le) false
| p_rec pr => is_quantum_var n pr
| p_send _ _ e pr =>
  match e with
  | Op _ _ => if is_in n e then false else is_quantum_var n pr
  | _ => if is_in n e then negb (is_var_used n pr) else is_quantum_var n pr
  end
| p_recv p lPr => fold_left orb (to_list (smap (is_quantum_var (S n)) lPr)) false
| p_newq pr => is_quantum_var (S n) pr
| p_unitary _ U le pr => fold_left orb (map (is_in n) le) false || is_quantum_var n pr
| p_measure e pr => is_in n e || is_quantum_var (S n) pr
| p_ite e pr1 pr0 => 
  if is_in n e then
    false
  else 
    is_quantum_var n pr1 || is_quantum_var n pr0 
| p_var _ le => fold_left orb (map (is_in n) le) false
end.



Definition string_of_nat (n : nat) : string :=
  NilZero.string_of_uint (Nat.to_uint n). 

Definition to_python_bool (b: bool) := 
match b with
| true => "True"
| false => "False"
end.

Definition tabs (i: nat) :=  concat "" (repeat tab i).

Fixpoint to_python_expr (variable_map: list (bool * string)) (e: expression) : option (bool * string) := (*boolean represents if it is quantum *)
match e with
| Val v => 
    (match v with
    | Nat n => Some (false, (string_of_nat n))
    | Bool b => Some (false, (to_python_bool b))
    | QVal q => Some (true, qr_to_string q)
    end)
| Var x => nth_error variable_map x
| Op o le => 
  match o, le with
  | Plus, (a::b::nil) => 
    (match to_python_expr variable_map a, to_python_expr variable_map b with
    | Some (false, sa), Some (false, sb) => Some (false, "(" ++ sa ++ ") + (" ++ sb ++ ")")
    | _, _ => None
    end)
  | Minus, (a::b::nil) => 
    (match to_python_expr variable_map a, to_python_expr variable_map b with
    | Some (false, sa), Some (false, sb) => Some (false, "(" ++ sa ++ ") - (" ++ sb ++ ")")
    | _, _ => None
end)
  | Leq, (a::b::nil) => 
    (match to_python_expr variable_map a, to_python_expr variable_map b with
    | Some (false, sa), Some (false, sb) => Some (false, "(" ++ sa ++ ") <= (" ++ sb ++ ")")
    | _, _ => None
end)
  | Not, (a::nil) => 
    (match to_python_expr variable_map a with
    | Some (false, sa) => Some (false, "not (" ++ sa ++ ")")
    | _ => None
    end)
  | And, (a::b::nil) => 
    (match to_python_expr variable_map a, to_python_expr variable_map b with
    | Some (false, sa), Some (false, sb)=> Some (false, "(" ++ sa ++ ") and (" ++ sb ++ ")")
    | _, _ => None
end)
  | Or, (a::b::nil) => 
    (match to_python_expr variable_map a, to_python_expr variable_map b with
    | Some (false, sa), Some (false, sb) => Some (false, "(" ++ sa ++ ") or (" ++ sb ++ ")")
    | _, _ => None
end)
  | Beq, (a::b::nil) => 
    (match to_python_expr variable_map a, to_python_expr variable_map b with
    | Some (false, sa), Some (false, sb)=> Some (false, "(" ++ sa ++ ") == (" ++ sb ++ ")")
    | _, _ => None
end)
  | _, _ => None
end
end.

Definition send_classical tab_depth p data : string :=  
  tabs tab_depth ++ "context.csockets[" ++ quotation_mark ++ p ++ quotation_mark ++ "].send(" ++ data ++ ")"++newline.

Definition recv_classical (tab_depth: nat) (p var: string)  :=
tabs tab_depth ++ var ++" = yield from context.csockets[" ++ quotation_mark ++ p ++ quotation_mark ++ "].recv()"++newline.

Definition send_qubit (tab_depth: nat) (p data: string) := 
  tabs tab_depth ++ "yield from send_qubit(context, connection, " ++ quotation_mark ++ p ++ quotation_mark ++ ", " ++ data ++")"++newline.

Definition recv_qubit (tab_depth: nat) (p var: string)  := 
  tabs tab_depth ++ var ++ " = yield from recv_qubit(context, connection, " ++ quotation_mark ++ p ++ quotation_mark ++ ")"++newline.

Definition python_send tab_depth b p data : string :=
match b with
| true => send_qubit tab_depth p data
| false => send_classical tab_depth p data
end.

Definition sort_is_quantum (s: sort) : bool :=
match s with
| Qubit => true
| _ => false
end.

Definition encode_gate {dim} tab_depth variable_map (U: quantum_gate dim) le spr :=
match U, le with
| UH, (a::nil) =>
  match to_python_expr variable_map a with
  | Some (true, sa) => 
      Some (tabs tab_depth ++ sa ++ ".H()"++newline ++ spr)
  | _ => None
  end
| US, (a::nil) =>
  match to_python_expr variable_map a with
  | Some (true, sa) => 
      Some (tabs tab_depth ++ sa ++ ".S()"++newline ++ spr)
  | _ => None
  end
| UT, (a::nil) =>
  match to_python_expr variable_map a with
  | Some (true, sa) => 
      Some (tabs tab_depth ++ sa ++ ".T()"++newline ++ spr)
  | _ => None
  end
| UCNOT, (a::b::nil) => 
  match to_python_expr variable_map a, to_python_expr variable_map b with
  | Some (true, sa), Some (true, sb) => 
      Some (tabs tab_depth ++ sa ++ ".cnot(" ++ sb ++ ")"++newline ++ spr)
  | _, _ => None
  end
| _, _ => None
end.

Fixpoint cases_smap
    (f : nat -> nat -> option ltt -> list (bool * string) -> process -> option string)
    (index tab_depth rec_depth: nat)
    (opt_branches : option (fin -> option (sort * ltt)))
    (variable_map: list (bool * string)) (p label fresh_var_name: string)
    (sl: slist process) : option string :=
match sl with
| slist_x pr =>
  let '(is_q, next_T) :=
    match opt_branches with
    | Some br =>
        match br index with
        | Some (s, T') => (sort_is_quantum s, Some T')
        | None => (is_quantum_var 0 pr, None)
        end
    | None => (is_quantum_var 0 pr, None)
    end in
  match f (S tab_depth) rec_depth next_T ((is_q, fresh_var_name) :: variable_map) pr with
  | None => None
  | Some s => Some (tabs tab_depth ++ "if " ++ label ++ " == " ++ string_of_nat index ++ ":"++newline ++ 
  (if is_q then 
      recv_qubit (S tab_depth) p fresh_var_name 
    else
      recv_classical (S tab_depth) p fresh_var_name) ++ s)
  end 
| slist_xs (Some pr) sl =>
  let '(is_q, next_T) :=
    match opt_branches with
    | Some br =>
        match br index with
        | Some (s, T') => (sort_is_quantum s, Some T')
        | None => (is_quantum_var 0 pr, None)
        end
    | None => (is_quantum_var 0 pr, None)
    end in
  match f (S tab_depth) rec_depth next_T ((is_q, fresh_var_name) :: variable_map) pr,
        cases_smap f (S index) tab_depth rec_depth opt_branches variable_map p label fresh_var_name sl with
  | Some s, Some ssl => 
   Some (tabs tab_depth ++ "if " ++ label ++ " == " ++ string_of_nat index ++ ":"++newline ++ 
    (if is_q then 
      recv_qubit (S tab_depth) p fresh_var_name 
    else
      recv_classical (S tab_depth) p fresh_var_name) ++ s ++ ssl)
  | _, _ => None
  end
| slist_xs None sl => cases_smap f (S index) tab_depth rec_depth opt_branches variable_map p label fresh_var_name sl
end.

Fixpoint process_to_squid_typed (tab_depth rec_depth: nat) (opt_T : option ltt) (variable_map: list (bool * string)) (pr: process): option string :=
match pr with
| p_end le => Some (tabs tab_depth ++ "return {}" ++ newline)
| p_rec pr => 
  match process_to_squid_typed (S tab_depth) (S rec_depth) opt_T variable_map pr with
  | Some spr =>
      let epilogue :=
        match rec_depth with
        | 0 => ""
        | S parent_id =>
            tabs tab_depth ++ "if _rec_target == " ++ string_of_nat parent_id ++ ":" ++ newline ++
            tabs (S tab_depth) ++ "_rec_target = None" ++ newline ++
            tabs (S tab_depth) ++ "continue" ++ newline ++
            tabs tab_depth ++ "else:" ++ newline ++
            tabs (S tab_depth) ++ "break" ++ newline
        end in
      Some (tabs tab_depth ++ "while True:" ++ newline ++ spr ++ epilogue)
  | None => None
  end

| p_send (Pt p) n e pr =>
  let next_T :=
    match opt_T with
    | Some (ltt_send _ br) =>
        match br n with
        | Some (_, T') => Some T'
        | None => None
        end
    | _ => None
    end in
  match to_python_expr variable_map e, process_to_squid_typed tab_depth rec_depth next_T variable_map pr with
  | Some (b, se), Some sP => 
      Some (send_classical tab_depth p (string_of_nat n) ++ (*Sending the label as a classical int*)
      python_send tab_depth b p se ++ sP)
  | _, _ => None
  end

| p_recv (Pt p) lpr => 
  let fresh_var_name := "x" ++ string_of_nat (List.length variable_map) in
  let opt_branches :=
    match opt_T with
    | Some (ltt_recv _ br) => Some br
    | _ => None
    end in
  match cases_smap process_to_squid_typed 0 tab_depth rec_depth opt_branches variable_map p "label" fresh_var_name lpr with
  | Some sr => 
    Some (recv_classical tab_depth p "label" ++ sr)
  | None => None
  end

| p_newq pr => 
  let fresh_var_name := "q" ++ string_of_nat (List.length variable_map) in
  match process_to_squid_typed tab_depth rec_depth opt_T ((true, fresh_var_name) :: variable_map) pr with
    | Some sP => 
        Some (tabs tab_depth ++ fresh_var_name ++ " = Qubit(connection)"++newline ++ sP)
    | None => None
  end

| p_unitary n U le pr => 
  match process_to_squid_typed tab_depth rec_depth opt_T variable_map pr with
  | Some spr => 
    encode_gate tab_depth variable_map U le spr
  | None => None
  end

| p_measure e pr => 
  let fresh_var_name := "c" ++ string_of_nat (List.length variable_map) in
  (match to_python_expr variable_map e, process_to_squid_typed tab_depth rec_depth opt_T ((false, fresh_var_name) :: variable_map) pr with
    | Some (true, se), Some sP => 
        Some (tabs tab_depth ++ fresh_var_name ++ " = " ++ se ++ ".measure()"++newline ++
        tabs tab_depth ++ "yield from connection.flush()"++newline ++
        tabs tab_depth ++ fresh_var_name ++ " = bool(" ++ fresh_var_name ++ ")"++newline ++ sP)
    | _, _ => None
  end)

| p_ite e pr1 pr0 => 
  (match to_python_expr variable_map e,
         process_to_squid_typed (tab_depth + 1) rec_depth opt_T variable_map pr1,
         process_to_squid_typed (tab_depth + 1) rec_depth opt_T variable_map pr0 with
    | Some (false, se), Some spr1, Some spr0 => 
        Some (tabs tab_depth ++ "if " ++ se ++ ":"++newline ++ spr1 ++ 
        tabs tab_depth ++ "else:"++newline ++ spr0)
    | _, _, _ => None
    end)

| p_var n le =>
  if Nat.ltb n rec_depth then
    let flush_stmt := tabs tab_depth ++ "yield from connection.flush()" ++ newline in
    if Nat.eqb n 0 then
      Some (flush_stmt ++ tabs tab_depth ++ "continue" ++ newline)
    else
      let target := rec_depth - 1 - n in
      Some (flush_stmt ++
            tabs tab_depth ++ "_rec_target = " ++ string_of_nat target ++ newline ++
            tabs tab_depth ++ "break" ++ newline)
  else
    None
end.

Definition process_to_squid (tab_depth rec_depth: nat) (variable_map: list (bool * string)) (pr: process): option string :=
  process_to_squid_typed tab_depth rec_depth None variable_map pr.

Fixpoint participant_list_string (l: list participant):=
match l with
|nil => ""
|(Pt p)::nil => quotation_mark ++ p ++ quotation_mark
|(Pt p)::tl => quotation_mark ++ p ++ quotation_mark ++ ", " ++ participant_list_string tl
end.

(*A conservative estimate for maximum qubits. Treats each recv as receiving a qubit*)
Fixpoint max_qubit_count (pr: process) :=
match pr with
| p_end le => 0
| p_rec pr => max_qubit_count pr
| p_send (Pt p) n e pr => max_qubit_count pr
| p_recv (Pt p) lpr => S (fold_left max (to_list (smap max_qubit_count lpr)) 0)
| p_newq pr => S (max_qubit_count pr)
| p_unitary n U le pr => max_qubit_count pr
| p_measure e pr => max_qubit_count pr
| p_ite e pr1 pr0 => max (max_qubit_count pr1) (max_qubit_count pr0)
| p_var n le => 0
end.

Definition create_class_typed (participants: list participant) (p: participant) (opt_T : option ltt) (P: process) :=
let other_participants := participant_list_string (remove participant_dec p participants) in
match p, process_to_squid_typed 2 0 opt_T nil P with
| Pt p, Some prog =>  
Some ("class "++p++"Program(Program):"++newline++
  tabs 1 ++ "@property"++newline++
  tabs 1 ++ "def meta(self) -> ProgramMeta:"++newline++
  tabs 2 ++ "return ProgramMeta("++newline++
  tabs 2 ++ "name="++quotation_mark++"tutorial_program"++quotation_mark++","++newline++
  tabs 2 ++ "csockets=["++other_participants++"],"++newline++
  tabs 2 ++ "epr_sockets=["++other_participants++"],"++newline++
  tabs 2 ++ "max_qubits="++string_of_nat (max_qubit_count P)++newline++
  tabs 1 ++ ")"++newline++newline++
  tabs 1 ++ "def run(self, context: ProgramContext):"++newline++
  tabs 2 ++ "connection = context.connection"++newline++
  tabs 2 ++ "_rec_target = None"++newline++
  prog++newline++
  tabs 2 ++ "return {}")
| _, _ => None
end.

Definition create_class (participants: list participant) (p: participant) (P: process) :=
  create_class_typed participants p None P.

Definition session_to_squid_typed (s: session) (delta: typing_context):=
let participants := map fst s.(FMap.elems _ _) in
ListFunctions.strip_option (map (fun pP => 
match create_class_typed participants (fst pP) (FMap.m _ _ delta (fst pP)) (snd pP) with 
|Some s => Some (fst pP, s) 
|None => None 
end) s.(FMap.elems _ _)).

Definition session_to_squid (s: session):=
let participants := map fst s.(FMap.elems _ _) in
ListFunctions.strip_option (map (fun pP => 
match create_class participants (fst pP) (snd pP) with 
|Some s => Some (fst pP, s) 
|None => None 
end) s.(FMap.elems _ _)).

Definition compile_QT q := session_to_squid (quantum_teleportation q).

Definition compile_QT_typed q :=
  session_to_squid_typed (quantum_teleportation q)
    (FMap.insert (FMap.insert (FMap.insert (FMap.insert FMap.empty_fmap
      ExamplesHelpers.Alice L_A) ExamplesHelpers.Bob L_B)
      ExamplesHelpers.Source L_S) ExamplesHelpers.Env L_E).


Require Import Extraction ExtrOcamlBasic ExtrOcamlNativeString.
Extraction Language OCaml.
Set Extraction Output Directory ".".

Extract Constant qubit_reference => "string".
Extract Constant qr_to_string => "fun x -> x".

Extraction "converter.ml" compile_QT compile_QT_typed.