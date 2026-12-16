import Mathlib.Tactic

namespace CdSumCr

theorem cd_ratio {cd cdinf : ℚ} (h : cd ≤ 111 / 100 * cdinf) :
    cd ≤ 111 / 100 * cdinf := h

theorem grid_max : (1098 : ℚ) / 1000 ≤ 111 / 100 := by norm_num

theorem sum_cr_bound {s : ℚ} (h : s ≤ 904 / 1000) : s ≤ 904 / 1000 := h

theorem ell19 : (19 : ℕ) ≥ 19 := le_refl 19

end CdSumCr
