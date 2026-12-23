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

Definition orb (b1:bool) (b2:bool) : bool :=
  match b1 with
  | true ⇒ true
  | false ⇒ b2
  end.

Definition andb (b1:bool) (b2:bool) : bool :=
  match b1 with
  if b1 then b2
  else false
  end.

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

Compute (mult 3 3).

End NatPlayground2.





(* Proof by Simplification *)
Example plus_1_1 : 1 + 1 = 2.
Proof. simpl. reflexivity. Qed.

Theorem plus_O_n : forall n:nat, 0 + n = n.
Proof.
  intros n. simpl. reflexivity. Qed.

Theorem plus_O_n' : forall n:nat, 0 + n = n.
Proof.
  intros n. reflexivity. Qed.

Theorem plus_O_n'' : forall n:nat, 0 + n = n.
Proof.
  intros m. reflexivity. Qed.

Theorem plus_1_l : forall n:nat, 1 + n = S n.
Proof.
  intros n. simpl. reflexivity. Qed.

Theorem mult_0_l : forall n:nat, 0 * n = 0.
Proof.
  intros n. simpl. reflexivity. Qed.



(*Proof by rewriting*)
Theorem plus_id_example : forall n m:nat,
    n = m ->
    n + n = m + m .

Proof.
  intros n m .
  intros H.
  rewrite -> H.
  reflexivity. Qed.


Fixpoint eqb (n m : nat) : bool :=
  match n with
  | O => match m with
        | O => true
        | S m' => false
        end
  | S n' => match m with
           | O => false
           | S m' => eqb n' m'
           end
  end.


Notation "x =? y" := (eqb x y) (at level 70) : nat_scope.

(*Proof by Case Analysis*)
Theorem plus_1_neq_0 : forall n : nat,
    (n + 1) =? 0 = false.
Proof.
  intros n. destruct n as [| n'] eqn:E.
  - reflexivity.
  - reflexivity. Qed.

Theorem negb_involutive : forall b : bool,
    negb (negb b) = b.
Proof.
  intros b. destruct b eqn:E.
  - reflexivity.
  - reflexivity. Qed.


Theorem andb_commutative : forall b c, andb b c = andb c b.
Proof.
  intros b c. destruct b eqn:Eb.
  - destruct c eqn:Ec.
    + reflexivity.
    + reflexivity.
  - destruct c eqn:Ec.
    + reflexivity.
    + reflexivity.
Qed.

Theorem andb_commutative' : forall b c, andb b c = andb c b.
Proof.
  intros b c. destruct b eqn:Eb.
  { destruct c eqn:Ec.
    { reflexivity.}
    { reflexivity.} }
  { destruct c eqn:Ec.
    { reflexivity.}
    { reflexivity.} }
Qed.

Theorem andb3_exchange :
  ∀ b c d, andb (andb b c) d = andb (andb b d) c.
Proof.
  intros b c d. destruct b eqn:Eb.
  - destruct c eqn:Ec.
    { destruct d eqn:Ed.
      - reflexivity.
      - reflexivity. }
    { destruct d eqn:Ed.
      - reflexivity.
      - reflexivity. }
  - destruct c eqn:Ec.
    { destruct d eqn:Ed.
      - reflexivity.
      - reflexivity. }
    { destruct d eqn:Ed.
      - reflexivity.
      - reflexivity. }
Qed.
