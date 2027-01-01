import Mathlib

/-!
# B17 first-certification slope tests: staged core slice

Staged slice of part `lean-cc7e8bd0014a`, from notes n-08b6c0ba28 §1
and n-7ec91daf1c.  With slope `L = 393218 * 3^k / 2^(j+19)`
(here `k = e + o_j`, `e = 5` or `7`): positivity, root test
`L < 4` and depth-one child test `2L/3 < 4`, each cleared of
denominators in rational and natural form.

Remaining open for the part remainder: slope-equality exclusion /
trichotomy, grid gap through `j ≤ 48`, representative-ratio factor,
and the full "valid pruned backward certificate iff slope hit"
statement with the backward-tree definitions.
-/

namespace B17SlopeTests

/-- The B17 slope `L = 393218 * 3^k / 2^(j+19)`. -/
def slope (k j : ℕ) : ℚ := 393218 * 3 ^ k / 2 ^ (j + 19)

private theorem two_pow_pos (j : ℕ) : (0 : ℚ) < 2 ^ (j + 19) :=
  pow_pos (by norm_num) _

theorem slope_pos (k j : ℕ) : 0 < slope k j := by
  unfold slope
  exact div_pos (mul_pos (by norm_num) (pow_pos (by norm_num) k))
    (two_pow_pos j)

/-- Root test, denominators cleared (rational form). -/
theorem slope_lt_four_iff (k j : ℕ) :
    slope k j < 4 ↔ (393218 * 3 ^ k : ℚ) < 4 * 2 ^ (j + 19) := by
  unfold slope
  rw [div_lt_iff₀ (two_pow_pos j)]

/-- Root test, denominators cleared (natural form). -/
theorem slope_lt_four_iff_nat (k j : ℕ) :
    slope k j < 4 ↔ 393218 * 3 ^ k < 4 * 2 ^ (j + 19) := by
  rw [slope_lt_four_iff]
  constructor <;> intro h <;> exact_mod_cast h

/-- Child test `2L/3 < 4` is `L < 6`. -/
theorem child_lt_four_iff (k j : ℕ) :
    2 * slope k j / 3 < 4 ↔ slope k j < 6 := by
  constructor <;> intro h <;> linarith

/-- Child test, denominators cleared (rational form). -/
theorem slope_lt_six_iff (k j : ℕ) :
    slope k j < 6 ↔ (393218 * 3 ^ k : ℚ) < 6 * 2 ^ (j + 19) := by
  unfold slope
  rw [div_lt_iff₀ (two_pow_pos j)]

/-- Child test, denominators cleared (natural form). -/
theorem child_lt_four_iff_nat (k j : ℕ) :
    2 * slope k j / 3 < 4 ↔ 393218 * 3 ^ k < 6 * 2 ^ (j + 19) := by
  rw [child_lt_four_iff, slope_lt_six_iff]
  constructor <;> intro h <;> exact_mod_cast h

end B17SlopeTests
