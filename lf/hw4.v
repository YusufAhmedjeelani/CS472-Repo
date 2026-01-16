From LF Require Import Logic.
Set Default Goal Selector "!".

(** **** Exercise: 1 star, standard (and_assoc)

    (In the following proof of associativity, notice how the _nested_
    [intros] pattern breaks the hypothesis [H : P /\ (Q /\ R)] down into
    [HP : P], [HQ : Q], and [HR : R].  Finish the proof.) *)

Theorem and_assoc : forall P Q R : Prop,
  P /\ (Q /\ R) -> (P /\ Q) /\ R.
Proof.
  intros P Q R [HP [HQ HR]].
  split.
  - split.
    + apply HP.
    + apply HQ.
  - apply HR.
Qed.

(** **** Exercise: 2 stars, standard (mult_is_O) *)
Lemma mult_is_O :
  forall n m, n * m = 0 -> n = 0 \/ m = 0.
Proof.
  intros n m H.
  destruct n as [| n'].
  - left. reflexivity.
  - destruct m as [| m'].
    + right. reflexivity.
    + simpl in H. 
      discriminate H.
Qed.
(** [] *)

(** **** Exercise: 1 star, standard (or_commut) *)
Theorem or_commut : forall P Q : Prop,
  P \/ Q  -> Q \/ P.
Proof.
  intros P Q H.
  destruct H as [HP | HQ].
  - right. apply HP.
  - left. apply HQ.
Qed.
(** [] *)

(** **** Exercise: 1 star, standard, especially useful (contrapositive) *)
Theorem contrapositive : forall (P Q : Prop),
  (P -> Q) -> (~Q -> ~P).
Proof.
   intros P Q H.
   unfold not.
   intros HnotQ HP.
   apply H in HP.
   apply HnotQ in HP.
   apply HP.
Qed.
(** [] *)

(** **** Exercise: 3 stars, standard (or_distributes_over_and) *)
Theorem or_distributes_over_and : forall P Q R : Prop,
  P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R).
Proof.
split.
  - intros H. 
    destruct H as [HP | [HQ HR]].
    + split.
      * left. apply HP.
      * left. apply HP.
    + split.
      * right. apply HQ.
      * right. apply HR.
  - intros [H1 H2]. 
    destruct H1 as [HP | HQ].
    + left. apply HP.
    + destruct H2 as [HP | HR].
      * left. apply HP.
      * right. split.
         -- assumption.
         -- assumption.
Qed.

(** [] *)

(** **** Exercise: 1 star, standard, especially useful (dist_not_exists)

    Prove that "[P] holds for all [x]" implies "there is no [x] for
    which [P] does not hold."  (Hint: [destruct H as [x E]] works on
    existential assumptions!)  *)

Theorem dist_not_exists : forall (X:Type) (P : X -> Prop),
  (forall x, P x) -> ~ (exists x, ~ P x).
Proof.
  intros X P H.
  unfold not at 1.
  intros Hnot.
  destruct Hnot as [x Hnot].
  apply Hnot.
  apply H.
Qed.
(** [] *)

(** **** Exercise: 2 stars, standard (In_app_iff) *)
Theorem In_app_iff : forall A l l' (a:A),
  In a (l++l') <-> In a l \/ In a l'.
Proof.
  intros A l. induction l as [|a' l' IH].
  - simpl. intros l' a. split.
    + intros H. right. assumption.
    + intros [H | H].
      * contradiction.
      * assumption.
  - simpl. intros l'' a. split.
    + intros [H | H].
      * left. left. assumption.
      * apply IH in H. destruct H as [H | H].
        -- left. right. assumption.
        -- right. assumption.
    + intros [ [H | H] | H].
      * left. assumption.
      * right. apply IH. left. assumption.
      * right. apply IH. right. assumption.
Qed.
(** [] *)

(** **** Exercise: 2 stars (nth_error_In) *)
Theorem nth_error_In : forall {A} n (x : A) l,
  nth_error l n = Some x -> In x l.
Proof.
  intros A n x l.
  generalize dependent n.
  induction l as [| h t IH].
  - intros n H. simpl in H. discriminate H.
  - intros n H.
    destruct n as [| n'].
    + simpl in H. injection H as Hx. left. assumption.
    + simpl in H. right. apply IH with (n := n'). assumption.
Qed.


(** [] *)

(** **** Exercise: 3 stars, standard, especially useful (All)

    We noted above that functions returning propositions can be seen as
    _properties_ of their arguments. For instance, if [P] has type
    [nat -> Prop], then [P n] says that property [P] holds of [n].

    Drawing inspiration from [In], write a recursive function [All]
    stating that some property [P] holds of all elements of a list
    [l]. To make sure your definition is correct, prove the [All_In]
    lemma below.  (Of course, your definition should _not_ just
    restate the left-hand side of [All_In].) *)

Fixpoint All {T : Type} (P : T -> Prop) (l : list T) : Prop :=
  match l with
  | [] => True
  | x :: xs => P x /\ All P xs
  end.

Theorem All_In :
  forall T (P : T -> Prop) (l : list T),
    (forall x, In x l -> P x) <->
    All P l.
Proof.
  intros T P l.
  split.
  - intros H. induction l as [| h t IH].
    + constructor.
    + constructor.
      * apply H. left. reflexivity.
      * apply IH. intros x Ht. apply H. right. assumption.
  - intros H x Hx.
    induction l as [| h t IH].
    + destruct Hx. 
    + simpl in Hx.
      destruct H as [Ph Pt]. 
      destruct Hx as [Hx | Hx].
      * subst. assumption.
      * apply IH; assumption.
Qed.
(** [] *)

(** **** Exercise: 3 stars, standard (even_double_conv) *)
Lemma even_double_conv : forall n, exists k,
  n = if even n then double k else S (double k).
Proof.
  induction n as [| n IH].
  - exists 0. reflexivity.
  - destruct IH as [k IH]. rewrite even_S.
    destruct (even n) eqn:Heven.
    + exists k. rewrite IH. reflexivity.
    + exists (S k). rewrite IH. reflexivity.
Qed.
(** [] *)

(** **** Exercise: 3 stars, standard (logic_practice) *)
Lemma logic_test : forall P Q R S, P /\ (exists x : nat, (S /\ Q x) \/ (S /\ R x)) ->
  (exists y, P /\ Q y) \/ (S /\ exists y, R y).
Proof.
  intros P Q R S [Hp Hb].
  destruct Hb as [x Hx].
  destruct Hx as [[Hs Hq] | [Hs Hr]].
  - left. exists x. split.
     + apply Hp.
     + apply Hq.
  - right. split.
     + apply Hs.
     + exists x.
    apply Hr.
Qed.
(** [] *)

(** **** Exercise: 2 stars, standard (logical_connectives)

    The following theorems relate the propositional connectives studied
    in this chapter to the corresponding boolean operations. *)

Theorem andb_true_iff : forall b1 b2:bool,
  b1 && b2 = true <-> b1 = true /\ b2 = true.
Proof.
  intros b1 b2.
  split.
  - intros H. split.
    + destruct b1.
      * reflexivity.
      * simpl in H. discriminate H.
    + destruct b2.
      * reflexivity.
      * destruct b1; simpl in H; discriminate H.
  - intros [H1 H2]. rewrite H1, H2. reflexivity.
Qed.

Theorem orb_true_iff : forall b1 b2,
  b1 || b2 = true <-> b1 = true \/ b2 = true.
Proof.
intros b1 b2. split.
- intros H. destruct b1.
  + left. reflexivity.
  + destruct b2.
    * right. reflexivity.
    * discriminate H.
- intros [H1 | H2].
  + rewrite H1. simpl. reflexivity. 
  + rewrite H2. destruct b1; simpl; reflexivity.
Qed.

(** [] *)

(* grad exercise *)
(** **** Exercise: 3 stars, standard (excluded_middle_irrefutable)

    Proving the consistency of Coq with the general excluded middle
    axiom requires complicated reasoning that cannot be carried out
    within Coq itself.  However, the following theorem implies that it
    is always safe to assume a decidability axiom (i.e., an instance
    of excluded middle) for any _particular_ Prop [P].  Why?  Because
    the negation of such an axiom leads to a contradiction.  If [~ (P
    \/ ~P)] were provable, then by [de_morgan_not_or] as proved above,
    [P /\ ~P] would be provable, which would be a contradiction. So, it
    is safe to add [P \/ ~P] as an axiom for any particular [P].

    Succinctly: for any proposition P,
        [Coq is consistent ==> (Coq + P \/ ~P) is consistent]. *)

Theorem excluded_middle_irrefutable: forall (P : Prop),
  ~ ~ (P \/ ~ P).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)