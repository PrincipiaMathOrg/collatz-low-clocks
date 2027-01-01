import Mathlib
import Collatz.Community.Ledger.ThrDThrBounds

/-! [lean-c] Stage 19 draft for lean-18a4a177c455: cases (i)/(ii)
normalized bound assembly.  If A_N ≤ A0/(1-eps) with the paper's
A0 and eps caps, then A_N < 5/24 ≤ R(z*) (stage 23), so the
normalized c_A is below the normalized threshold.  Identification
of A_N, A0, eps with the (s,a,delta) parameters is a later stage,
NOT claimed here. -/

namespace CollatzConjecture.ThrDCase12

open CollatzConjecture.ThrDThrBounds

/-- Case (i) delta > D: A0 ≤ 9/32, eps ≤ 17/1024. -/
theorem case_i_lt {AN A0 eps : ℝ} (hAN : AN ≤ A0 / (1 - eps))
    (hA0 : 0 ≤ A0) (hA : A0 ≤ (1 / 2) * (9 / 32)) (heps : eps ≤ 17 / 1024) :
    AN < 5 / 24 := by
  have hmono := div_one_sub_mono hA0 hA heps (by norm_num : (17 : ℝ) / 1024 < 1)
  have hconst : (1 / 2 : ℝ) * (9 / 32) / (1 - 17 / 1024) < 5 / 24 := by
    norm_num
  linarith [hAN, hmono, hconst]

/-- Case (ii) delta = D, (s,a) non-special: A0 ≤ 43/256,
eps ≤ 17/512. -/
theorem case_ii_lt {AN A0 eps : ℝ} (hAN : AN ≤ A0 / (1 - eps))
    (hA0 : 0 ≤ A0) (hA : A0 ≤ 43 / 256) (heps : eps ≤ 17 / 512) :
    AN < 5 / 24 := by
  have hmono := div_one_sub_mono hA0 hA heps (by norm_num : (17 : ℝ) / 512 < 1)
  have hconst : (43 : ℝ) / 256 / (1 - 17 / 512) < 5 / 24 := by norm_num
  linarith [hAN, hmono, hconst]

end CollatzConjecture.ThrDCase12
