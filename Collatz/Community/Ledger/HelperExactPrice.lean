import Mathlib
import Collatz.Community.Ledger.ThreeRow303Closed

/-! Exact helper price equality at `c % 288 ∈ {217, 1}` (delegate
lean-2babdc407d63, source thinking-k n-dd3f97e9f0).

Zero slack in the weight303 chain at the helper classes: the factor is
the full `step budget * step budget` (not Cheap7), the height-six weight
is exactly `cap * rank c` (not Bottom, `off_price`), and `rank c` is
exactly `weight 5 * (152 * c)` (not Free: mark `(36,1)` hits since
`c % 36 = 1`). Hence `ThreeRow303Closed.weight c` is exactly
`(step budget)^2 * cap * (weight 5 * 152) * c`, with no inequality
anywhere. The further cost/stock equalities (at_retained/at_protected)
live in the upstream `Collatz.Ledger.Power*` chain, whose Community
landing is currently blocked by the duplicate Ledger-vs-Community
aggregate clash (n-bbacaac78c, n-9301c548fa); they are not claimed here.
Nothing here proves S-cover, persistence, or Collatz. -/

namespace CollatzConjecture.HelperExactPrice

open TriplingNineStackedThree (rank weight Bottom Free)
open ThreeCompanionSevenRank (Cheap7)
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank

theorem not_cheap7_of_helper {c : ℕ} (h : c % 288 = 217 ∨ c % 288 = 1) :
    ¬ Cheap7 c := by
  rintro (⟨row, -⟩ | ⟨row, -, -, -⟩ | ⟨row, -, -, -⟩) <;> omega

theorem not_bottom_of_helper {c : ℕ} (h : c % 288 = 217 ∨ c % 288 = 1) :
    ¬ Bottom c := by
  rintro (row | row | row) <;> omega

theorem not_free_of_helper {c : ℕ} (h : c % 288 = 217 ∨ c % 288 = 1) :
    ¬ Free c := by
  intro hf
  have h36 : c % 36 ≠ 1 := hf.1 (36, 1) (by decide)
  omega

theorem factor_budget_of_helper {c : ℕ} (h : c % 288 = 217 ∨ c % 288 = 1) :
    ThreeLowPairRank.factor ThreeRow303Closed.budget c =
      ThreeLowPairRank.step ThreeRow303Closed.budget *
        ThreeLowPairRank.step ThreeRow303Closed.budget :=
  factor_old _ _ (Or.inl (not_cheap7_of_helper h))

theorem heightSix_W_of_helper {c : ℕ} (h : c % 288 = 217 ∨ c % 288 = 1) :
    ThreeHeightSixRank.W c = cap * rank c :=
  off_price c (not_bottom_of_helper h)

theorem rank_of_helper {c : ℕ} (h : c % 288 = 217 ∨ c % 288 = 1) :
    rank c = weight 5 * (152 * c) := by
  unfold rank
  rw [if_neg (not_free_of_helper h)]

theorem weight303_of_helper {c : ℕ} (h : c % 288 = 217 ∨ c % 288 = 1) :
    ThreeRow303Closed.weight c =
      (ThreeLowPairRank.step ThreeRow303Closed.budget *
        ThreeLowPairRank.step ThreeRow303Closed.budget) *
        cap * (weight 5 * 152) * c := by
  show ThreeLowPairRank.W ThreeRow303Closed.budget c = _
  unfold ThreeLowPairRank.W
  rw [factor_budget_of_helper h, heightSix_W_of_helper h, rank_of_helper h]
  ring

#print axioms not_cheap7_of_helper
#print axioms not_bottom_of_helper
#print axioms not_free_of_helper
#print axioms factor_budget_of_helper
#print axioms heightSix_W_of_helper
#print axioms rank_of_helper
#print axioms weight303_of_helper

end CollatzConjecture.HelperExactPrice
