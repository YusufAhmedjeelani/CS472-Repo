From iris.base_logic Require Import iprop.
From iris.proofmode Require Import proofmode.
From iris.heap_lang Require Import lang proofmode notation par.
Set Default Goal Selector "!".

Section temp5.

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
End temp5.