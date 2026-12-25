import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage11
open Fc012CorrectedStage10 Fc012CorrectedStage11

/-! Fc012CorrectedStage12 for lean-b5a0e173fb47: witness assembly.
For s>=16, at c0=1/V^2 in [0,2], every partner gap (i<=s+2,
o<3) is >= 5/8-4/V: ACDE i=s+2 stage7 exact, ACDE i<=s+1
stage11, DEAC stage8, EACD stage10. Hence by
le_Epeak_of_forall_gap, 5/8-4/V <= Epeak s 2 (2s). Combined with
stage6 hid_le upper bounds this is the corrected E sandwich
lower half; Gamma NOT established. -/
namespace Fc012CorrectedStage12

open Fc012CorrectedStage1 Fc012CorrectedStage7 Fc012CorrectedStage8
  Fc012CorrectedStage10 Fc012CorrectedStage11

theorem le_Epeak_witness {s : ℕ} (hs : 16 ≤ s) :
    5 / 8 - 4 / (3 / 2 : ℝ) ^ s ≤ Epeak s 2 (2 * s) := by
  apply le_Epeak_of_forall_gap (c := 1 / ((3 / 2 : ℝ) ^ s) ^ 2)
  · positivity
  · have hV : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hV]
  · intro i hi o ho
    have hi' : i ≤ s + 2 := by
      have : min (s + 2) (s + 2 + 2 * s) = s + 2 := by
        apply min_eq_left; omega
      rwa [this] at hi
    interval_cases o
    · by_cases hi2 : i = s + 2
      · subst hi2
        exact gap_r_acde_at_c0_ge s 2
      · exact gap_acde_at_c0_ge hs (by omega)
    · exact gap_deac_at_c0_ge hi'
    · exact gap_eacd_at_c0_ge hs hi'

end Fc012CorrectedStage12
