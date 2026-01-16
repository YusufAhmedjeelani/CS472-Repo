From LF Require Import Induction Lists.
Import NatList.

(* Induction *)
(** **** Exercise: 2 stars, standard, especially useful (basic_induction)

    Prove the following using induction. You might need previously
    proven results. *)

Theorem mul_0_r : forall n:nat,
  n * 0 = 0.
Proof.
induction n.
simpl. reflexivity.
simpl. apply IHn.

Qed.

Theorem plus_n_Sm : forall n m : nat,
  S (n + m) = n + (S m).
Proof.
intros.
  induction n as [| n' IHn'].
  - simpl. reflexivity.
  - simpl. rewrite -> IHn'. reflexivity.

Qed.

Theorem add_comm : forall n m : nat,
  n + m = m + n.
Proof.
intros n m.
  induction n as [| n' IHn'].
 - simpl. rewrite (add_0_r m). reflexivity.
 - simpl. rewrite IHn'. rewrite plus_n_Sm. reflexivity.
Qed.

Theorem add_assoc : forall n m p : nat,
  n + (m + p) = (n + m) + p.
Proof.
 intros n m p.
  induction n as [| n' IHn'].
 - reflexivity.
 - simpl. rewrite -> IHn'. reflexivity.
  
Qed.
(** [] *)

(** **** Exercise: 2 stars, standard (double_plus)

    Consider the following function, which doubles its argument: *)

Fixpoint double (n:nat) :=
  match n with
  | O => O
  | S n' => S (S (double n'))
  end.

(** Use induction to prove this simple fact about [double]: *)

Lemma double_plus : forall n, double n = n + n .
Proof.
intros n.
  induction n as [| n' IHn'].
  - simpl. reflexivity.
 - simpl. rewrite IHn'. rewrite plus_n_Sm. reflexivity.

Qed.
(** [] *)

(** **** Exercise: 2 stars, standard (leb_S) *)
Theorem leb_S : forall n : nat,
  (n <=? S n) = true.
Proof.
 intros n.
  induction n as [| n' IHn'].
  - reflexivity.
  - assumption.
Qed.
(** [] *)

(** **** Exercise: 3 stars, standard, especially useful (mul_comm)

    Use [assert] to help prove [add_shuffle3].  You don't need to
    use induction yet. *)

Theorem add_shuffle3 : forall n m p : nat,
  n + (m + p) = m + (n + p).
Proof.
 intros n m p. 
  induction n as [| n' IHn'].
 - simpl. reflexivity.
 - simpl. rewrite IHn'. rewrite plus_n_Sm. reflexivity.

Qed.

(** Now prove commutativity of multiplication.  You will probably want
    to look for (or define and prove) a "helper" theorem to be used in
    the proof of this one. Hint: what is [n * (1 + k)]? *)

Theorem mul_comm : forall m n : nat,
  m * n = n * m.
Proof.
  intros m n. 
  induction n.
  simpl. rewrite <- mult_n_O. reflexivity.
  simpl. rewrite add_comm.
  rewrite <- mult_n_Sm.
  rewrite IHn.
  reflexivity.
Qed.


(** [] *)

(* Lists *)
(** **** Exercise: 1 star, standard (snd_fst_is_swap) *)
Theorem snd_fst_is_swap : forall (p : natprod),
  (snd p, fst p) = swap_pair p.
Proof.
    intros. destruct p. simpl. reflexivity.

Qed.


(** [] *)

(** **** Exercise: 2 stars, standard, especially useful (list_funs)

    Complete the definitions of [nonzeros], [oddmembers], and
    [countoddmembers] below. Have a look at the tests to understand
    what these functions should do. *)

Fixpoint nonzeros (l:natlist) : natlist :=
  match l with
  | [] => []
  | 0 :: tl => nonzeros tl
  | m :: t => m :: nonzeros t 

  end.

Example test_nonzeros:
  nonzeros [0;1;0;2;3;0;0] = [1;2;3].
Proof.
    simpl. reflexivity.
Qed.

Fixpoint oddmembers (l:natlist) : natlist :=
  match l with
  | [] => []
  | m :: t => if odd m then m :: oddmembers t else oddmembers t

  end.

Example test_oddmembers:
  oddmembers [0;1;0;2;3;0;0] = [1;3].
Proof.
  intros. simpl. reflexivity.
Qed.

(** For the next problem, [countoddmembers], we're giving you a header
    that uses the keyword [Definition] instead of [Fixpoint].  The
    point of stating the question this way is to encourage you to
    implement the function by using already-defined functions, rather
    than writing your own recursive definition. *)

Definition countoddmembers (l:natlist) : nat :=
  length(oddmembers l).

Example test_countoddmembers1:
  countoddmembers [1;0;3;1;4;5] = 4.
Proof.
  intros. simpl. reflexivity. 
Qed.

Example test_countoddmembers2:
  countoddmembers [0;2;4] = 0.
Proof.
  intros. simpl. reflexivity.
Qed.

Example test_countoddmembers3:
  countoddmembers nil = 0.
Proof.
  intros. simpl. reflexivity.
Qed.

(** Exercise: 2 stars, standard (incr_sum)

  Write a function incr_list that takes a natlist l and a nat n, and returns a list
  where n has been added to each element of l. For instance, incr_list 2 [3; 4; 5]
  should return [5; 6; 7]. Feel free to add more test cases to check your solution. 

Fixpoint incr_list *)

Fixpoint incr_list (n : nat) (l : natlist) : natlist :=
  match l with
  | nil => nil
  | m :: t => (m + n) :: incr_list n t
  end.



Example incr_list_test1 : incr_list 2 [3; 4; 5] = [5; 6; 7].
Proof. reflexivity. Qed.

(** Write a function sum_list that takes a natlist l and returns a nat equal to
    the sum of all the elements of the list. For instance, sum_list [3; 4; 5]
    should return 12. *)

(* Fixpoint sum_list ... *)

Fixpoint sum_list (l : natlist) : nat :=
  match l with
  | nil => 0
  | m :: t => m + sum_list t
  end.

Example sum_list_test1 : sum_list [3; 4; 5] = 12.
Proof. reflexivity. Qed.

(** Grad exercise:
    State and prove a theorem relating the value of sum_list (incr_list n l) to
    the value of sum_list l. *)

(**[] *)

(** **** Exercise: 3 stars, standard (list_exercises)

    More practice with lists: *)

Theorem app_nil_r : forall l : natlist,
  l ++ [] = l.
Proof.
  intros.
  induction l as [| h t IH].
  - simpl. reflexivity.
  - simpl. rewrite -> IH. reflexivity.

Qed.

Theorem rev_app_distr: forall l1 l2 : natlist,
  rev (l1 ++ l2) = rev l2 ++ rev l1.
Proof.
  intros. 
  induction l1 as [| h t IH]. 

  - simpl. rewrite -> app_nil_r. reflexivity.
  - simpl. rewrite IH. simpl. rewrite <- app_assoc. reflexivity.

Qed.

(** An _involution_ is a function that is its own inverse. That is,
    applying the function twice yield the original input. *)
Theorem rev_involutive : forall l : natlist,
  rev (rev l) = l.
Proof.
  intros.
  induction l as [| h t IH].
  - simpl. reflexivity.
  (**apply inverse*)
  -simpl. rewrite -> rev_app_distr. rewrite -> IH. reflexivity.
  
Qed.

(** There is a short solution to the next one.  If you find yourself
    getting tangled up, step back and try to look for a simpler
    way. *)

Theorem app_assoc4 : forall l1 l2 l3 l4 : natlist,
  l1 ++ (l2 ++ (l3 ++ l4)) = ((l1 ++ l2) ++ l3) ++ l4.
Proof.
  intros.
  -rewrite -> app_assoc. rewrite -> app_assoc. reflexivity.
Qed.


(** An exercise about your implementation of [nonzeros]: *)

Lemma nonzeros_app : forall l1 l2 : natlist,
  nonzeros (l1 ++ l2) = (nonzeros l1) ++ (nonzeros l2).
Proof.
  intros.
  induction l1 as [| h t IH].
  -simpl. reflexivity.
  - destruct h. 
    + simpl. rewrite IH. reflexivity.
    + simpl. rewrite IH. reflexivity.
Qed.



(** **** Exercise: 2 stars, standard (hd_error)

    Using the same idea, fix the [hd] function from earlier so we don't
    have to pass a default element for the [nil] case.  *)

Definition hd_error (l : natlist) : natoption:=
  match l with
  | [] => None
  | h :: _ => Some h
  end.

Example test_hd_error1 : hd_error [] = None.
Proof. reflexivity. Qed.

Example test_hd_error2 : hd_error [1] = Some 1.
Proof. reflexivity. Qed.

Example test_hd_error3 : hd_error [5;6] = Some 5.
Proof. reflexivity. Qed.

(** [] *)

(** **** Exercise: 1 star, standard, optional (option_elim_hd)

    This exercise relates your new [hd_error] to the old [hd]. *)

Theorem option_elim_hd : forall (l:natlist) (default:nat),
  hd default l = option_elim default (hd_error l).
Proof.
  intros.
  destruct l.
  - reflexivity.
  - reflexivity.
Qed.