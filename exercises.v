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
Module NatPlayground .
Inductive nat : Type :=
  | O
  | S (n : nat).

Check (S(S(S(S O)))).
(* ===> 4 : nat *)
Fixpoint add (m n : nat) : nat :=
  match m with
  | O => n
  | S (m') => S (add m' n)
  end.


Check (add (S (S O)) (S O)).


(* FixedPoint factorial (n:nat): nat := *)
(*   match n with *)
(*   | O => 1 *)
(*       | S () *)


(* Exercise: 1 star, standard (ltb) *)

End NatPlayground.
