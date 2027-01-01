import Mathlib.Tactic

namespace ProtectedDensityQuantifierArithmetic

theorem density_iff {k Opost : ℝ} (hk : 0 < k) :
    (Opost + k + 1) / (5 * k) < 62 / 100 ↔ Opost < 21 / 10 * k - 1 := by
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem post_density {k Opost : ℝ} (hk : 0 < k)
    (h : Opost < 21 / 10 * k - 1) : Opost / (4 * k) < 525 / 1000 := by
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem post_density_iff {k Opost : ℝ} (hk : 0 < k) :
    Opost / (4 * k) < 525 / 1000 ↔ Opost < 21 / 10 * k := by
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

end ProtectedDensityQuantifierArithmetic
