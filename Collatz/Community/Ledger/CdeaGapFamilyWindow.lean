import Mathlib
import Collatz.Community.Ledger.CdeaGapWinningBoxes

/-! [lean-c] Stage10 for lean-febf58d527c2: s=4,a=1 family window
endpoint algebra (run57): lo(U)=162/(162U-113) (DD root),
hi(U)=130/(81(U-1)) (DM root), U=(3/2)^d. Window nonempty for
U>1, and consecutive windows overlap lo(3U/2)<hi(U) once
U>1568/1377. Full delta=4..9 components NOT established. -/
namespace CollatzConjecture.CdeaGap

noncomputable def famLo (U : ℝ) : ℝ := 162 / (162 * U - 113)
noncomputable def famHi (U : ℝ) : ℝ := 130 / (81 * (U - 1))

theorem famLo_pos {U : ℝ} (hU : 1 < U) : 0 < famLo U := by
  unfold famLo
  apply div_pos (by norm_num)
  linarith

theorem famHi_pos {U : ℝ} (hU : 1 < U) : 0 < famHi U := by
  unfold famHi
  apply div_pos (by norm_num)
  linarith

theorem fam_window_nonempty {U : ℝ} (hU : 1 < U) :
    famLo U < famHi U := by
  unfold famLo famHi
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem fam_overlap {U : ℝ} (hU : (1568 : ℝ) / 1377 < U) :
    famLo (3 * U / 2) < famHi U := by
  have hU1 : (1 : ℝ) < U := by linarith
  unfold famLo famHi
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem famLo_antitone {U V : ℝ} (hU : 1 < U) (hUV : U ≤ V) :
    famLo V ≤ famLo U := by
  unfold famLo
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  linarith

theorem famHi_antitone {U V : ℝ} (hU : 1 < U) (hUV : U ≤ V) :
    famHi V ≤ famHi U := by
  unfold famHi
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  linarith

end CollatzConjecture.CdeaGap
