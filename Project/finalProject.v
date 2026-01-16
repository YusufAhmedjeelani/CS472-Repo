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
      ⌜ hd = NONEV ⌝ (*If the list is empty, then the head is NONEV which is Null*)
  (*Otherwise there are values in the list*)
  | v :: xs' =>
      ∃ (l : loc) (next : val),
        ⌜ hd = #l ⌝ ∗ (*hd points to l*)
        l ↦ (#v, next) ∗ (*There exists some (Val, Next Node) at l*)
        LLnode next xs'(*Recursive to the next part of the list*)
  end.

End LLnode_def.

(* This is a general purpose lemma that
  shows if the list matchs heap structure then LLnode holds.
  hd := a pointer to head of list
  xs := list of integers
*)
Lemma LLnode_valid_general `{!heapGS Σ} (hd : val) (xs : list Z) :
 (match xs with
   | [] => ⌜ hd = NONEV ⌝
   | v :: xs' => (*Derived from isList from LinkedLists.v *)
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
  iDestruct "H" as (l next) "(-> & Hl & Hrest)". (*Iris lecture 4 slide 15*)
  iExists l, next.
  iSplit. done.
  iSplitL "Hl". iFrame.
  iExact "Hrest".

Qed.


Section Insert.

Context `{!heapGS Σ}.

(* This inserts element n at the position in xs
  n := value to insert
  pos := position to insert at
  xs := list to insert into
*)
Fixpoint Insert (n : Z) (pos : nat) (xs : list Z) : list Z :=
  match pos, xs with
  | 0, _ => n :: xs
  | S p', [] => [n]
  | S p', x :: xs' => x :: Insert n p' xs' 
  end.

End Insert.


(* This simmulates inserting 3 at index 2 of list 1,2,4
  to yield the list 1,2,3,4. Lemma derived from ChatGPT
*) 
Lemma insert_spec `{!heapGS Σ} (l1 l2 l4 : loc) :
  {{{ l1 ↦ (#1, #l2) ∗
      l2 ↦ (#2, #l4) ∗
      l4 ↦ (#4, NONEV) }}}
    let: "node2" := ! #l2 in
    let: "new" := ref (#3, #l4) in
    #l2 <- (#2, "new");;
    #l1
  {{{ v, RET v; LLnode v (Insert 3 2 [1%Z; 2%Z; 4%Z]) }}}.
Proof.
  iIntros (Φ) "[Hl1 [Hl2 Hl4]] HΦ".
 
  (* Read second node from heap*)
  wp_load. wp_let.
 
  (* Allocate a new node (#3, #l4) *)
  wp_alloc l3 as "Hl3". wp_let.

  (* Point to new node*)
  wp_store. iModIntro.

  (* Rebuild LLnode (Insert 3 2 [1;2;4]) = [1;2;3;4] *)
  iApply "HΦ".
  iApply (LLnode_valid_general with "[-]").
  iExists l1, #l2. iSplit. done. iSplitL "Hl1". { iFrame. }

  iApply (LLnode_valid_general with "[-]").
  iExists l2, #l3. iSplit. done. iSplitL "Hl2". { iFrame. }

  iApply (LLnode_valid_general with "[-]").
  iExists l3, #l4. iSplit. done. iSplitL "Hl3". { iFrame. }

  iApply (LLnode_valid_general with "[-]").
  iExists l4, NONEV. iSplit. done. iSplitL "Hl4". { iFrame. }

  iPureIntro. reflexivity.
Qed.


Section Delete.

Context `{!heapGS Σ}.


(* This removes the element at index pos or does nothing if out of bounds
  pos := position to delete
  xs := list to delete from
*)
Fixpoint Delete (pos : nat) (xs : list Z) : list Z :=
  match pos, xs with
  | _, [] => []                          
  | 0, x :: xs' => xs'                  
  | S p', x :: xs' => x :: Delete p' xs'
  end.

End Delete.

(* This simulates deleting index 1 from 1,2,3
  yielding 1. Lemma dereived from insert_spec.
*)
Lemma delete_spec `{!heapGS Σ} (l1 l2 l3 : loc) :
  {{{ l1 ↦ (#1, #l2) ∗
      l2 ↦ (#2, #l3) ∗
      l3 ↦ (#3, NONEV) }}}
    let: "node1" := ! #l1 in
    let: "node2" := ! #l2 in
    let: "next2" := Snd "node2" in
    #l1 <- (#1, "next2");;
    #l1
  {{{ v, RET v; LLnode v (Delete 1 [1%Z; 2%Z; 3%Z]) }}}.
Proof.
  iIntros (Φ) "[Hl1 [Hl2 Hl3]] HΦ".

  (* Read node1 *)
  wp_load. wp_let.

  (* Read node2 *)
  wp_load. wp_let.

  (* Retrieve next field of node2 (13) *)
  iDestruct "Hl2" as "[_ Hl2]".
  wp_proj. wp_let.

  (* Update node1 to point to 13 *)
  wp_store.
  iModIntro.
  iApply "HΦ".

  iApply (LLnode_valid_general with "[-]").
  iExists l1, #l3. iSplit. done. iSplitL "Hl1". { iFrame. }
 
  iApply (LLnode_valid_general with "[-]").
  iExists l3, NONEV. iSplit. done. iSplitL "Hl3". { iFrame. }
 
  iPureIntro. reflexivity.
Qed.

Section length.
Context `{!heapGS Σ}.

(*Calcuate length of a linked list by recursively traversing nodes*)
(*Derived from ChatGPT*)
Definition length : val :=
  (rec: "length" "hd" :=
    if: "hd" = NONEV
    then #0 (*If list is empty then length is 0*)
    else
      let: "node" := !"hd" in
      let: "next" := Snd "node" in
      #1 + ("length" "next"))%V. (*Increment if there is node and recurse on next value*)

(*Show list [1,2,3] has length of 3*)
(*Derived from insert and delete*)
Lemma length_spec (l1 l2 l3 : loc) :
  {{{ l1 ↦ (#1, #l2) ∗
      l2 ↦ (#2, #l3) ∗
      l3 ↦ (#3, NONEV) }}}
      length #l1
  {{{ v, RET v;
       ⌜ v = #3 ⌝ ∗              (* length of [1;2;3] *)
       l1 ↦ (#1, #l2) ∗
       l2 ↦ (#2, #l3) ∗
       l3 ↦ (#3, NONEV) }}}.
Proof.
  iIntros (Φ) "(Hl1 & Hl2 & Hl3) HΦ".

  (*Call length on l1*)
  wp_rec. wp_pures. wp_load. wp_let. wp_proj. wp_let.

  (*Call length on l2*)
  wp_rec. wp_pures. wp_load. wp_let. wp_proj. wp_let.
  
  (*Call length on l3*)
  wp_rec. wp_pures. wp_load. wp_let. wp_proj. wp_let.

  (*Enter base case*)
  wp_rec. wp_pures.
  iModIntro.
  simpl.
  iApply ("HΦ" with "[Hl1 Hl2 Hl3]").
  iFrame. (*Sum values against expected length*)
  iPureIntro. simpl. done.
Qed.

End length.