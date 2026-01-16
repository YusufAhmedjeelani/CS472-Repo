From iris.heap_lang Require Import lang proofmode notation.
Set Default Goal Selector "!".

Section hw6.

Context `{!heapGS Σ}.

Fixpoint isList (l : val) (xs : list val) : iProp Σ :=
  match xs with
  | [] => ⌜l = NONEV⌝  (* NONEV = null pointer *)
  | x :: xs => ∃ (hd : loc) l', ⌜l = SOMEV (#hd)⌝ ∗
                                hd ↦ (x, l') ∗ isList l' xs
  end.

(* exercise: inc_spec (2 stars) *)
Definition inc : val :=
  rec: "inc" "l" :=
    match: "l" with
      NONE => #()
    | SOME "hd" => (* hd ↦ (h, t) *)
        let: "h" := Fst (! "hd") in
        let: "t" := Snd (! "hd") in
        "hd" <- ("h" + #1, "t");;
        "inc" "t"
    end.

Lemma inc_spec (l : val) (xs : list Z) :
  {{{ isList l ((λ x : Z, #x) <$> xs) }}}
    inc l
  {{{ RET #(); isList l ((λ x, #(x + 1)) <$> xs)}}}.
Proof.
  (**
    The proof proceeds by structural induction in [xs]. As [l] changes in each
    iteration, we must universally quantify over it to strengthen the induction
    hypothesis.
  *)
  generalize dependent l.
  induction xs as [|x xs' IH].
  - (* Base Case: xs = [] *)
    iIntros (l) "%Φ -> HΦ".
    simpl.
    wp_rec.
    wp_match.
    by iApply "HΦ".
  - (* Induction step: xs = x :: xs' *)
    (* exercise *)
    iIntros (l) "%Φ H HΦ".
    simpl.
Admitted.

(* exercise: append_spec (2 stars) *)
Definition append : val :=
  rec: "append" "l1" "l2" :=
    match: "l1" with
      NONE => "l2"
    | SOME "hd" =>
        let: "x" := Fst (!"hd") in
        let: "l1'" := Snd (!"hd") in
        let: "r" := "append" "l1'" "l2" in
        "hd" <- ("x", "r");;
        SOME "hd"
    end.

Lemma append_spec (l1 l2 : val) (xs ys : list val) :
  {{{ isList l1 xs ∗ isList l2 ys }}}
    append l1 l2
  {{{ l, RET l; isList l (xs ++ ys) }}}.
Proof.
  revert ys l1 l2.
  induction xs as [| x xs' IH]; simpl.
  - iIntros (ys l1 l2) "%Φ [-> H2] HΦ".
    wp_rec.
    wp_pures.
    by iApply "HΦ".
  - iIntros (ys l1 l2) "%Φ [(%hd & %l' & -> & Hhd & H1) H2] HΦ".
    wp_rec.
    wp_pures.
    wp_load.
    wp_load.
    wp_pures.
    wp_apply (IH with "[$H1 $H2]").
    iIntros "%l Hl".
    wp_store.
    wp_pures.
    iApply "HΦ".
    iModIntro.
    iExists hd, l.
    by iFrame.
Qed.

(* exercise: sum_list_coq (2 stars)
   Write a function sum_list_coq that takes a list Z (i.e., a list of numbers)
   and returns its sum. Make *)
Fixpoint sum_list_coq (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => x + sum_list_coq xs
  end.


Example sum_list_coq_ex_1 : sum_list_coq [] = 0.
Proof. simpl. reflexivity. Qed. 

Example sum_list_coq_ex_2 : sum_list_coq [1; 2; 3]%Z = 6.
Proof. simpl. reflexivity. Qed.

(* exercise: sum_list_spec (3 stars)
   Here is a HeapLang function that sums a list: *)
Definition sum_list : val :=
  rec: "sum_list" "l" :=
    match: "l" with
      NONE => #0
    | SOME "hd" =>
        let: "h" := Fst (!"hd") in
        let: "t" := Snd (!"hd") in
        "h" + "sum_list" "t"
    end.

(* State and prove a specification for sum_list saying that sum_list computes
   the same thing as sum_list_coq on its argument. *)

Lemma sum_list_spec l xs :
  {{{ isList l (map (fun x : Z => #x) xs) }}}
    sum_list l
  {{{ RET #(foldr Z.add 0 xs); isList l (map (fun x : Z => #x) xs) }}}.
Proof.
  (* We prove this by induction on the list [xs]. We keep [l] general
     and will specialize it in each case. *)
  revert l.
  induction xs as [| x xs' IH]; intros l.
  - (* -------------------- Base case: xs = [] -------------------- *)
    iIntros (Φ) "Hlist HΦ".
    (* The [isList l []] predicate ensures [l = NONE]. We extract that fact. *)
    iDestruct "Hlist" as %Hnil. subst l.
    wp_rec.            (* Unfold the definition of [sum_list]. *)
    wp_match.          (* Match on [NONE] in the function body. *)
    (* At this point, the function returns [#0], which matches [foldr Z.add 0 []]. *)
    iApply "HΦ".       (* Apply the postcondition. *)
    done.

  - (* ---------------- Inductive case: xs = x :: xs' ---------------- *)
    iIntros (Φ) "Hlist HΦ".
    (*
       The predicate [isList l (map (fun x => #x) (x :: xs'))] tells us
       that [l = SOME hd] for some heap cell [hd], whose contents is
       a pair [(#x, l')], and [l'] is the pointer to the tail list.
    *)
    iDestruct "Hlist" as (hd l') "(%Heq & Hhd & Htail)".
    subst l. (* So now [l = SOME hd]. *)

    wp_rec.            (* Unfold [sum_list]. *)
    wp_match.          (* This time we match on [SOME hd]. *)
    (*
       We now load the head’s contents from memory. The pair inside [hd]
       is (#x, l'). 
    *)
    wp_load. wp_proj. wp_let. (* Head value: #x. *)
    wp_load. wp_proj. wp_let. (* Tail pointer: l'. *)

    wp_pures.          (* Simplify the expression: we have "x + sum_list l'". *)

    (*
       Now we apply the induction hypothesis to compute [sum_list l'].
       We know [l'] corresponds to the tail [xs'], so we have
       [isList l' (map (fun x => #x) xs')].
    *)
    wp_apply (IH with "Htail").
    iIntros "Htail'".  (* After IH, we get back the same [isList] for the tail. *)

    wp_pures.          (* The function adds x to the result of sum_list on the tail. *)

    (*
       Finally, we show that the entire list structure is preserved,
       and the function’s return value is #(foldr Z.add 0 (x :: xs')).
    *)
    iApply "HΦ".
    iExists hd, l'.    (* Rebuild the [isList] structure for x :: xs'. *)
    iFrame.
    done.
Qed.


(* grad exercise *)
(* Write a HeapLang function that implements "repeat", the Coq library function
   that takes a value x and a number n and returns a list with n x's (e.g.,
   repeat 3 5 = [3; 3; 3; 3; 3]). Write and prove a spec showing that your function
   correctly implements repeat.
   Hint: When the number is greater than 0, you will need to use ref to allocate a
   new list cell. *)
(* Definition repeat_list : val := ...*)

(* Lemma repeat_list_spec:
  {{{ ... }}}
  repeat_list x #n
  {{{ ... }}}. *)

End hw6.
