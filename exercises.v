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

Example test_nandb1: (nandb true false) = true.
Proof. simpl. reflexivity. Qed.

Example test_nandb2: (nandb false false) = true.
Proof. simpl. reflexivity. Qed.

Example test_nandb3: (nandb false true) = true.
Proof. simpl. reflexivity. Qed.

Example test_nandb4: (nandb true true) = false.
Proof. simpl. reflexivity. Qed.

Definition andb (b1:bool) (b2:bool) : bool :=
  if b1 then b2
  else false.

Notation "x && y" := (andb x y).

Definition andb3 (b1:bool) (b2:bool) (b3:bool): bool :=
  b1 && b2 && b3.


Example test_andb31: (andb3 true true true) = true.
Proof. simpl. reflexivity. Qed.

Example test_andb32: (andb3 false true true) = false.
Proof. simpl. reflexivity. Qed.

Example test_andb33: (andb3 true false true) = false.
Proof. simpl. reflexivity. Qed.

Example test_andb34: (andb3 true true false) = false.
Proof. simpl. reflexivity. Qed.


(* Exercise: 1 star, standard (factorial) *)

(* Module NatPlayground . *)
(*   Inductive nat : Type := *)
(*   | O *)
(*   | S (n : nat). *)

(* Definition pred (n:nat) : nat := *)
(*   match n with *)
(*   | O => O *)
(*   | S n' => n' *)
(*   end . *)

(* End NatPlayground . *)






(* ===> 4 : nat *)
(* Inductive nat : Type := *)
(*   | O *)
(*   | S (n : nat). *)

Fixpoint plus (m n : nat) : nat :=
  match m with
  | O => n
  | S (m') => S (plus m' n)
  end.

Notation "m + n" := (plus m n)
                      (at level 50, left associativity).
Compute 1 + 2.

Fixpoint mult (m n : nat) : nat :=
  match m with
  | O => O
  | S (m') => plus n (mult m' n)
  end.

Notation "m * n" := (mult m n)
                      (at level 40, left associativity).

Compute 2 * 5.

Fixpoint factorial (n:nat): nat :=
  match n with
  | O => 1
  | S (n') => mult n (factorial n')
  end.

Notation "n !" := (factorial n).
Compute 5!.

Example test_factorial1: (factorial 3) = 6.
Proof. simpl. reflexivity. Qed.

Example test_factorial2: (factorial 5) = (mult 10 12).
Proof. simpl. reflexivity. Qed.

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

(*less than or equal*)
Fixpoint leb (n m : nat) : bool :=
  match n with
  | O => true
  | S n' =>
      match m with
      | O => false
      | S m' => leb n' m'
      end
  end.

Example test_leb1: leb 2 2 = true.
Proof. simpl. reflexivity. Qed.

Example test_leb2: leb 2 4 = true.
Proof. simpl. reflexivity. Qed.

Example test_leb3: leb 4 2 = false.
Proof. simpl. reflexivity. Qed.


Notation "x =? y" := (eqb x y) (at level 70) : nat_scope.
Notation "x <=? y" := (leb x y) (at level 70) : nat_scope.

Example test_leb3': (4 <=? 2) = false.
Proof. simpl. reflexivity. Qed.

(* Exercise: 1 star, standard (ltb) *)

Fixpoint ltb (n m: nat) : bool :=
  match n with
  | O =>
      match m with
      | O => false
      | S m' => true
      end
  | S n' =>
      match m with
      | O => false
      | S m' => ltb n' m'
      end
  end.

Notation "x <? y" := (ltb x y) (at level 70) : nat_scope.

Example test_ltb1: (ltb 2 2) = false.
Proof. simpl. reflexivity. Qed.

Example test_ltb2: (ltb 2 4) = true.
Proof. simpl. reflexivity. Qed.

Example test_ltb3: (ltb 4 2) = false.
Proof. simpl. reflexivity. Qed.
