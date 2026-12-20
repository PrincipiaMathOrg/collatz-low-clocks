import Collatz.Community.Ledger.Row314BoardOriginalRemaining

namespace CollatzConjecture.Row314OriginalBuyerCut

open Row314BoardOriginalRemaining (Required)
open Row314CrossedFloorBatchCriterion (Remaining weight)
open Row314CommonRank (Below parent)

private theorem physical (u : ℕ) : parent (2*u) = 82+576*u := by
  change 82+288*(2*u) = 82+576*u
  omega

/-- Remove any family paid at the original buyer's rank. The complementary
    obligation retains the original guard, callback and both exclusions. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (licensed : ℕ → Prop)
    (paid : ∀ u, licensed (82+576*u) → Below weight P (82+576*u) →
      ThreeLowPairRank.Q P (82+576*u)) :
    Remaining P ↔ ∀ u, ¬licensed (82+576*u) → Required P u := by
  constructor
  · intro all u _
    exact all (2*u)
  · intro rest
    have every (u : ℕ) : Required P u := by
      by_cases hit : licensed (82+576*u)
      · intro _ _ _ _ below
        rw [physical u] at below ⊢
        exact paid u hit below
      · exact rest u hit
    exact (Row314BoardOriginalRemaining.remaining_iff inv).mpr (fun _ _ => every _)

end CollatzConjecture.Row314OriginalBuyerCut
