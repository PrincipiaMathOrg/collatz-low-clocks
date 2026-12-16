import Collatz.Community.Ledger.Row314RayWord

namespace CollatzConjecture.RayFortyTwoTerminal

open Function
open DirectFortyReceipts (buyer helper tOf)
open Row314CommonRank (Below)
open Row314SmallerTransfers (Meets)
open Row314Word (Runs clock)
open ThreeLowPairRank (Q)

noncomputable abbrev old := Row314CrossedFloorBatchCriterion.weight

/-- One strictly funded comparison, usable in either orientation. -/
def Comparison (b x y : ℕ) : Prop :=
  ∃ c, 0 < c ∧ c % 9 = 1 ∧ old c < old b ∧
    ((x = c ∧ y = 9*c-1) ∨ (x = 9*c-1 ∧ y = c))

private theorem iterate_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i n : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih (shortcutStep n))

private theorem meet_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (meet : Meets x y) : P x ↔ P y := by
  obtain ⟨i, j, eq⟩ := meet
  have right := iterate_label inv j y
  rw [← eq] at right
  exact (iterate_label inv i x).trans right.symm

private theorem comparison_label {P : ℕ → Prop} {b x y : ℕ}
    (below : Below old P b) (paid : Comparison b x y) : P x ↔ P y := by
  obtain ⟨c, pos, unit, fee, forward | reverse⟩ := paid
  · rw [forward.1, forward.2]
    exact below c pos unit fee
  · rw [reverse.1, reverse.2]
    exact (below c pos unit fee).symm

/-- Compose the two paid terminal comparisons at the original buyer's
    budget. No inequality between the terminal's price and the buyer's price is needed. -/
theorem pay_original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {v d x₁ y₁ x₂ y₂ : ℕ} {w : List Row314Word.Letter}
    (run : Runs w (helper v) d)
    (first : Comparison (buyer (tOf v)) x₁ y₁)
    (second : Comparison (buyer (tOf v)) x₂ y₂)
    (left : Meets d x₁) (middle : Meets y₁ x₂) (right : Meets y₂ (9*d-1))
    (below : Below old P (buyer (tOf v))) : Q P (buyer (tOf v)) := by
  obtain ⟨baseLeft, baseRight⟩ := DirectFortyReceipts.second v
  obtain ⟨runLeft, runRight⟩ := Row314Word.arms run
  change P (buyer (tOf v)) ↔ P (9*buyer (tOf v)-1)
  calc
    P (buyer (tOf v)) ↔ P (helper v) := meet_label inv ⟨33, 0, baseLeft⟩
    _ ↔ P d := meet_label inv ⟨clock w, 0, runLeft⟩
    _ ↔ P x₁ := meet_label inv left
    _ ↔ P y₁ := comparison_label below first
    _ ↔ P x₂ := meet_label inv middle
    _ ↔ P y₂ := comparison_label below second
    _ ↔ P (9*d-1) := meet_label inv right
    _ ↔ P (9*helper v-1) := (meet_label inv ⟨clock w, 0, runRight⟩).symm
    _ ↔ P (9*buyer (tOf v)-1) := (meet_label inv ⟨33, 0, baseRight⟩).symm

end CollatzConjecture.RayFortyTwoTerminal
