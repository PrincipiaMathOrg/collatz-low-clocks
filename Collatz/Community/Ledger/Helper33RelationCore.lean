import Mathlib.Tactic

-- 33-clock helper, second staged slice (lean-6f6bd21e0c65).
-- Distinct exact buyer/helper parameter relations.
-- NOT established: no Shield / no Mark for the actual helper,
-- CarrySix gcd sweep, Safe join replay, tariff bound.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.Helper33RelationCore

def buyerParam (w : ℕ) : ℕ := 18225 + 65536 * w
def helperParam (w : ℕ) : ℕ := 2278 + 8192 * w

theorem buyer_eq_eight_helper_add_one (w : ℕ) :
    buyerParam w = 8 * helperParam w + 1 := by
  unfold buyerParam helperParam; ring

theorem buyer_odd (w : ℕ) : buyerParam w % 2 = 1 := by
  unfold buyerParam; omega

theorem helper_even (w : ℕ) : helperParam w % 2 = 0 := by
  unfold helperParam; omega

theorem buyer_mod_three (w : ℕ) : buyerParam w % 3 = w % 3 := by
  unfold buyerParam; omega

theorem helper_mod_three (w : ℕ) :
    helperParam w % 3 = (1 + 2 * (w % 3)) % 3 := by
  unfold helperParam; omega

theorem buyer_gt_helper (w : ℕ) : helperParam w < buyerParam w := by
  have h := buyer_eq_eight_helper_add_one w
  unfold helperParam at h ⊢; omega

/-- Chart ratio band: the stated chart numerator lies strictly
    between 3x and 4x the stated denominator. -/
theorem chart_ratio_band :
    3 * 71494992131410 < 257073640316928 ∧
    257073640316928 < 4 * 71494992131410 := by norm_num

/-- Abstract successor-price form: a buyer priced as eight
    helpers plus one cannot be priced at or below eight helpers. -/
theorem eight_plus_one_gt {h b : ℕ} (hb : b = 8 * h + 1) :
    8 * h < b := by omega

end CollatzConjecture.Helper33RelationCore
