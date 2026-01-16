From LF Require Import Tactics.
Set Default Goal Selector "!".

(** **** Exercise: 2 stars, standard, optional (silly_ex)

    Complete the following proof using only [intros] and [apply]. *)
Theorem silly_ex : forall p,
  (forall n, even n = true -> even (S n) = false) ->
  (forall n, even n = false -> odd n = true) ->
  even p = true ->
  odd (S p) = true.
Proof.
intros n H_even H_odd H_ep.
  (*apply H_even*)
  (*apply H_odd*)
  apply H_odd.
  apply H_even.
  apply H_ep.
Qed.

(** **** Exercise: 2 stars, standard (apply_exercise1)

    You can use [apply] with previously defined theorems, not
    just hypotheses in the context.  Use [Search] to find a
    previously-defined theorem about [rev] from [Lists].  Use
    that theorem as part of your (relatively short) solution to this
    exercise. You do not need [induction]. *)

Theorem rev_exercise1 : forall (l l' : list nat),
  l = rev l' ->
  l' = rev l.
Proof.
  intros. 
  rewrite H. 
  symmetry. 
  apply rev_involutive.
Qed.
(** [] *)

(** **** Exercise: 3 stars, standard (injection_ex3) *)
Example injection_ex3 : forall (X : Type) (x y z : X) (l j : list X),
  x :: y :: l = z :: j ->
  j = z :: l ->
  x = y.
Proof.
  intros X x y z l j.
  intros H1 H2. 
  injection H1 as Hhd Htl.
  rewrite -> Hhd.
  assert (Heq: y :: l = z :: l).
  {transitivity j.
    - apply Htl.
    - apply H2. }
  injection Heq as Hhd'.
  symmetry. apply Hhd'.
Qed.

(** **** Exercise: 1 star, standard (discriminate_ex3) *)
Example discriminate_ex3 :
  forall (X : Type) (x y z : X) (l j : list X),
    x :: y :: l = [] ->
    x = z.
Proof.
  intros x y z contra. discriminate.
Qed.

(** **** Exercise: 2 stars, standard (eqb_true) *)
Theorem eqb_true : forall n m,
  n =? m = true -> n = m.
Proof.
  intros n.
  induction n as [| n' IH].
  - intros m H. destruct m as [| m'].
    + reflexivity.
    + discriminate.
  - intros m H.
    destruct m as [| m'].
    + discriminate.
    + simpl in H.
      apply IH in H.
      rewrite H.
      reflexivity.
Qed.
(** [] *)

(** **** Exercise: 3 stars, standard, especially useful (plus_n_n_injective)

    In addition to being careful about how you use [intros], practice
    using "in" variants in this proof.  (Hint: use [plus_n_Sm].) *)
Theorem plus_n_n_injective : forall n m,
  n + n = m + m ->
  n = m.
Proof.
  intros n.
  induction n as [| n' IH].
  - intros m H.
    simpl in H.
    destruct m as [| m'].
    + reflexivity.
    + discriminate H.
  - intros m H.
    simpl in H.
    destruct m as [| m'].
    + discriminate.
    + simpl in H.
      injection H as H.
      rewrite <- plus_n_Sm in H.
      rewrite <- plus_n_Sm in H.
      injection H as H.
      apply IH in H.
      apply f_equal.
      assumption.
Qed.
(** [] *)

(** **** Exercise: 3 stars, standard, especially useful (gen_dep_practice)

    Prove this by induction on [l]. *)

Theorem nth_error_after_last: forall (n : nat) (X : Type) (l : list X),
  length l = n ->
  nth_error l n = None.
Proof.
  intros n X l H.
  generalize dependent n.
  induction l as [|h t IHt].
  - simpl. reflexivity.
  - intros n H.
    simpl.
    destruct n as [|n'].
    + simpl in H. discriminate H.
    + simpl in H. apply IHt. injection H as H. apply H.
Qed.


(** [] *)

(** **** Exercise: 3 stars (rev_acc_length)
    Below is a "tail-recursive" definition of list reverse, which uses an
    accumulator variable acc to store the partially-reversed list more efficiently. *)
Fixpoint rev_acc {X : Type} (l acc : list X) :=
  match l with
  | [] => acc
  | h :: t => rev_acc t (h :: acc)
  end.

(** Prove the following theorem about the length of rev_acc. *)
Theorem rev_acc_length : forall (X : Type) (l acc : list X),
  length (rev_acc l acc) = length l + length acc.
Proof.
  intros X l.
  induction l as [| h t IH].
  - intros acc. simpl. reflexivity.
  - intros acc. simpl. rewrite -> IH. rewrite -> plus_n_Sm. reflexivity.
Qed.
(* grad exercise *)
(** **** Exercise: 3 stars, advanced (filter_exercise) *)
Theorem filter_exercise : forall (X : Type) (test : X -> bool)
                                 (x : X) (l lf : list X),
  filter test l = x :: lf ->
  test x = true.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)