Inductive bool : Type :=
| true
| false .

Definition negb (b:bool) : bool :=
  if b then false
  else true.

Notation "~ bruh" := (negb bruh) .

Definition nandb (b1:bool) (b2:bool) : bool :=
  if b1 then ~b2
  else true .

Check true.
(* ===> true : bool  *)

Check true
  : bool.

Check (negb false)
  : bool.

Check negb
  : bool -> bool.

Inductive rgb : Type :=
| red
| green
| blue .

Inductive color : Type :=
| black
| white
| primary (p : rgb) .

Definition monochrome (c : color) : bool :=
  match c with
  | black => true
  | white => true
  | primary p => false
  end .

Definition isred (c : color) : bool :=
  match c with
  | black => false
  | white => false
  | primary red => true
  | primary _ => false
  end .



Module TuplePlayground.

Inductive bit : Type :=
  | B1
  | B0.

Inductive nybble : Type :=
  | bits (b0 b1 b2 b3 : bit) .

Check (bits B1 B0 B1 B0)
  : nybble .

Definition all_zero (nb : nybble) : bool :=
  match nb with
  | (bits B0 B0 B0 B0) => true
  | (bits _ _ _ _) => false
  end .

Compute (all_zero (bits B0 B0 B0 B0)) = true .

Compute (all_zero (bits B0 B1 B0 B0)) = false .

End TuplePlayground .




Module NatPlayground .
  Inductive nat : Type :=
  | O
  | S (n : nat).

Definition pred (n:nat) : nat :=
  match n with
  | O => O
  | S n' => n'
  end .

End NatPlayground .



Check (S (S (S (S O)))).
(* ===> 4 : nat *)

Definition minustwo (n:nat) : nat :=
  match n with
  | O => O
  | S O => O
  | S (S n') => n'
  end.

Compute (minustwo 4).
(* ===> 2 : nat  *)

Check S : nat -> nat.
Check pred : nat -> nat.
Check minustwo : nat -> nat.

Fixpoint even (n:nat) : bool :=
  match n with
  | O => true
  | S O => false
  | S (S n') => even n'
  end .

Definition odd (n:nat) : bool :=
  negb (even n) .

Example test_odd1: odd 1 = true.
Proof. simpl. reflexivity. Qed.

Example test_odd2: odd 4 = false.
Proof. simpl. reflexivity. Qed.





Module NatPlayground2.
Fixpoint plus (n:nat)(m:nat) : nat :=
  match n with
  | O => m
  | S n' => S (plus n' m)
  end .

Compute (plus 3 2).
(* ===> 5 : nat *)

Fixpoint mult (n m : nat) : nat :=
  match n with
  | O => O
  | S n' => plus m (mult n' m)
  end .

Compute (plus 3 3).

End NatPlayground2.
