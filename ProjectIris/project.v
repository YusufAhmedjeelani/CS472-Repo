From iris.base_logic Require Import iprop.
From iris.proofmode Require Import proofmode.
From iris.heap_lang Require Import lang proofmode notation.

(* INVARIANTS NEEDED From iris.base_logic.lib Require Import invariants. *)

Section LLnode_def.

Context `{!heapGS Σ}.

(* This is the Node structure defination
  value, next node
  hd := a pointer to head of list
  xs := list of integers
*)
Fixpoint LLnode (hd : val) (xs : list Z) : iProp Σ :=
  match xs with
  | [] =>
      ⌜ hd = NONEV ⌝ (*If the list is empty, then the head must NONEV which is Null*)
  (*Otherwise there are values in the list*)
  | v :: xs' =>
      ∃ (l : loc) (next : val), 
        ⌜ hd = #l ⌝ ∗ (*hd points to l*)
        l ↦ (#v, next) ∗ (*There exists some (Val, Next Node) at l*)
        LLnode next xs'(*Recursive to the next part of the list*)
  end.

End LLnode_def.

(* We want prove validity for 3 types of list
  1. Empty list 0 Nodes
  2. Single list 1 Nodes
  3. Multiple list 2+ Nodes*)

(*We show that an empty LL *)
Lemma LLnode_valid_empty `{!heapGS Σ} :
  ⊢ LLnode NONEV [].
Proof.
  iPureIntro.
  reflexivity.
Qed.

(*We show that an LL with one node only has a single Int and points to NONEV/NULL*)
Lemma LLnode_valid_single `{!heapGS Σ} (l : loc) :
  l ↦ (#10, NONEV)
  ⊢ LLnode #l [10%Z].
Proof.
  iIntros "Hl".
  iExists l, NONEV.
  iSplit.
  { iPureIntro. reflexivity. }
  iSplitL "Hl".
  { iFrame. }
  iPureIntro.
  reflexivity.
Qed.

(*We show that an LL with 2 nodes has 2 ints and that the end state is NONEV/Null*)
Lemma LLnode_valid_multiple `{!heapGS Σ} (l1 l2 : loc) :
  l1 ↦ (#5, #l2) ∗
  l2 ↦ (#10, NONEV)
  ⊢ LLnode #l1 [5%Z; 10%Z].
Proof.
  iIntros "[Hl1 Hl2]".

  (* Step 1: unfold first node *)
  iExists l1, #l2.
  iSplit.
  { iPureIntro. reflexivity. }
  iSplitL "Hl1".
  { iFrame. }

  (* Step 2: unfold second node *)
  iExists l2, NONEV.
  iSplit.
  { iPureIntro. reflexivity. }
  iSplitL "Hl2".
  { iFrame. }

  (* Step 3: end of list *)
  iPureIntro.
  reflexivity.
Qed.

(*Now that we know we can meet those conditions, let's prove general validity*)

Lemma LLnode_valid_general `{!heapGS Σ} (hd : val) (xs : list Z) :
  (match xs with
   | [] => ⌜ hd = NONEV ⌝
   | v :: xs' =>
     ∃ (l : loc) (next : val),
       ⌜ hd = #l ⌝ ∗
       l ↦ (#v, next) ∗
       LLnode next xs'
   end) ⊢ LLnode hd xs.
Proof.
  revert hd.
  induction xs as [|v xs' IH]; intros hd.

  - (* Base case: xs = [] *)
    iIntros "H".
    iExact "H".

  - (* Inductive case: xs = v :: xs' *)
  iIntros "H".
  iDestruct "H" as (l next) "(-> & Hl & Hrest)".
  iExists l, next.
  iSplit; first done.
  iSplitL "Hl"; first iFrame.
  iExact "Hrest".

Qed.

(*Traverse*)
Definition traverse : val :=
  rec: "traverse" "hd" "p" :=
    if: "p" = #0 then
      "hd"
    else
      let: "node" := !"hd" in
      let: "next" := Snd "node" in
      "traverse" "next" ("p" - #1).


(*We will now prove insertion again in a few different cases
  1. Insert into empty list
  2. Insert at the head of a list
  3. Insert in the middle of a list 
  4. Insert at the end of a list*)

Section Insert.

Context `{!heapGS Σ}.

Fixpoint Insert (n : Z) (pos : nat) (xs : list Z) : list Z :=
  match pos, xs with
  | 0, _ => n :: xs
  | S p', [] => [n]
  | S p', x :: xs' => x :: Insert n p' xs'
  end.

End Insert.

Lemma insert_into_empty_spec `{!heapGS Σ} (v : Z) :
  {{{ ⌜True⌝ }}}
    ref (#v, NONEV)
  {{{ l, RET #l; LLnode #l [v] }}}.
Proof.
  iIntros (Φ) "_ HΦ".
  wp_alloc l as "Hl".
  iModIntro.
  iApply "HΦ".
  iExists l, NONEV.
  iSplit.
  { iPureIntro. reflexivity. }
  iSplitL "Hl".
  { iFrame. }
  iPureIntro.
  reflexivity.
Qed.

Lemma insert_1_at_head_spec `{!heapGS Σ} (hd : val) :
  {{{ LLnode hd [2%Z; 3%Z] }}}
    ref (#1, hd)
  {{{ l, RET #l; LLnode #l [1%Z; 2%Z; 3%Z] }}}.
Proof.
  iIntros (Φ) "HLLnode HΦ".
  wp_alloc l as "Hl". 
  iModIntro.
  iApply "HΦ".

  iExists l, hd.
  iSplit.
  { iPureIntro. reflexivity. } 
  iSplitL "Hl".
  { iFrame. } 

  iExact "HLLnode".
Qed.

(*INSET MIDDLE spec*)



