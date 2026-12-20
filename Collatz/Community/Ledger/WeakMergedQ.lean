import Collatz.Community.Ledger.MeetsQTransfer

/-! WeakMerged Q packaging (lean-c9924bd1091a, thinking-k a068
slice10, note n-8065b3d888). The Q-closed merger notion is
component-hitting, not equal-clock phase: `WeakMerged B` is
`Meets B (9*B-1)` in the `Row314SmallerTransfers.Meets` sense.
With invariance of `P` under `shortcutStep` this gives `Q P B`
directly via `MeetsQTransfer.meets_label`. The equal-clock
Merged form (stated as an explicit hypothesis, since importing
`OriginalPaidRayResidual.Merged` risks the duplicate-aggregate
blocker) implies WeakMerged with `i = j = t`, and both arms
reaching `{1, 2}` also implies WeakMerged. Below/shapes are NOT
established here; this is the consumer packaging only. -/

namespace CollatzConjecture.WeakMergedQ

open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open CollatzConjecture.MeetsQTransfer (Inv meets_label)

/-- Component-hitting merger: the trajectories of `B` and
`9*B-1` meet (not necessarily at equal clock). -/
def WeakMerged (B : ℕ) : Prop := Meets B (9 * B - 1)

/-- WeakMerged plus invariance gives `Q P B`. -/
theorem q_of_weakMerged {P : ℕ → Prop} (inv : Inv P) {B : ℕ}
    (h : WeakMerged B) : Q P B :=
  meets_label inv h

/-- The equal-clock Merged form, as an explicit hypothesis,
implies WeakMerged (take `i = j = t`). -/
theorem weakMerged_of_mergedForm {B : ℕ}
    (h : ∃ t, shortcutStep^[t] B = shortcutStep^[t] (9 * B - 1)) :
    WeakMerged B := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, t, ht⟩

/-- Both arms reaching `{1, 2}` implies WeakMerged: equal
values meet at once; the `{1, 2}` pair meets after one extra
step on the arm sitting at `1` (since `shortcutStep 1 = 2`). -/
theorem weakMerged_of_both_mem_pair {B : ℕ} {i j : ℕ}
    (hi : shortcutStep^[i] B = 1 ∨ shortcutStep^[i] B = 2)
    (hj : shortcutStep^[j] (9 * B - 1) = 1 ∨
      shortcutStep^[j] (9 * B - 1) = 2) :
    WeakMerged B := by
  have h1 : shortcutStep 1 = 2 := by decide
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact ⟨i, j, by rw [hi, hj]⟩
  · refine ⟨i + 1, j, ?_⟩
    rw [Function.iterate_succ_apply', hi, h1, hj]
  · refine ⟨i, j + 1, ?_⟩
    rw [Function.iterate_succ_apply', hj, h1, hi]
  · exact ⟨i, j, by rw [hi, hj]⟩

/-- Combined consumer form: both arms reaching `{1, 2}` plus
invariance gives `Q P B`. -/
theorem q_of_both_mem_pair {P : ℕ → Prop} (inv : Inv P) {B : ℕ}
    {i j : ℕ}
    (hi : shortcutStep^[i] B = 1 ∨ shortcutStep^[i] B = 2)
    (hj : shortcutStep^[j] (9 * B - 1) = 1 ∨
      shortcutStep^[j] (9 * B - 1) = 2) :
    Q P B :=
  q_of_weakMerged inv (weakMerged_of_both_mem_pair hi hj)

#print axioms q_of_weakMerged
#print axioms weakMerged_of_mergedForm
#print axioms weakMerged_of_both_mem_pair
#print axioms q_of_both_mem_pair

end CollatzConjecture.WeakMergedQ
