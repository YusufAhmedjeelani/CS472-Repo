From iris.base_logic Require Import iprop.
From iris.proofmode Require Import proofmode.
From iris.heap_lang Require Import lang proofmode notation par.
Set Default Goal Selector "!".

Section hw5.

Context `{!heapGS Σ}.

Lemma sep_assoc_1 (P Q R : iProp Σ) : P ∗ (Q ∗ R) ⊢ (P ∗ Q) ∗ R.
Proof.
  iIntros "H".
  iDestruct "H" as "[HP H2]".
  iDestruct "H2" as "[HQ HR]".
  iSplitR "HR". 
  - iSplitL "HP".
    + iApply "HP".
    + iApply "HQ".
  - iApply "HR".
Qed.

Lemma sep_ex_distr {A} (P : iProp Σ) (Φ : A → iProp Σ) :
  (P ∗ ∃ x, Φ x) ⊣⊢ ∃ x, P ∗ Φ x.
Proof.
  iSplit.
    - iIntros "H".
    iDestruct "H" as "[HP HΦ]".
    iDestruct "HΦ" as "[%y H]".
    iExists y.
    iFrame.
    - iIntros "H".
    iDestruct "H" as "[%y H]".
    iDestruct "H" as "[HP HΦ]".
    iSplitL "HP".
    + iApply "HP".
    + iExists y. iApply "HΦ".
  Qed.

(* added *)
Definition arith2 : expr :=
  let: "x" := #1 + #2 * #3 in
  let: "y" := #4 * #5 in
  "y" - "x".

Lemma arith2_spec : ⊢ WP arith2 {{ v, ⌜v = #13⌝ }}.
Proof.
   rewrite /arith2.
  wp_pures.
  iModIntro.
  iPureIntro.
  reflexivity.
Qed.

Definition double : val :=
  λ: "x",
  let: "v" := !"x" in
  "x" <- #2 * "v".

Lemma double_spec (l : loc) (v : Z) :
  {{{ l ↦ #v }}}
    double #l
  {{{ RET #(); l ↦ #(2 * v) }}}.
  iIntros (Φ) "Hl HΦ".
  wp_lam.
  wp_load.
  wp_pures.
  wp_store.
  iApply "HΦ".
  iFrame.
  iPureIntro.
  reflexivity.
Qed.

(* grad exercise *)
(** Write and prove a specification for the following program: *)
Definition alloc_sum : val :=
  λ: "x" "y",
  let: "r" := ref (!"x" + !"y") in
  "r".

End hw5.

