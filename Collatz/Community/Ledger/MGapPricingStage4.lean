import Mathlib
import Collatz.Community.Ledger.MGapPricingStage2
import Collatz.Community.Ledger.MGapPricingStage3

/- [lean-e] lean-d5868094e3a5 stage4 PREP do-not-submit until
stages2-3 land: oa=7/8 rigidity assembly (n-6833969f3d).
Deviation bounds and alpha > 1 are caller hypotheses (m-gap
pricing + gap monotonicity + word identification are NOT
established here). q2 odd is the regime-1 caller hypothesis.
Collatz not proved. -/

namespace CollatzConjecture.MGapPricing

theorem oa7_rigid {alpha : ℝ} {q2 q3 q4 q5 q6 : ℕ}
    (h1 : 1 < alpha) (hq2odd : Odd q2)
    (hb2 : alpha ≤ (1 / 2 : ℝ) ^ 4
      + 2 * (1 / 2 : ℝ) ^ (4 + q2) * ((3 / 2 : ℝ) ^ 7 - 3 / 2))
    (hb3 : 1 ≤ q3 → alpha ≤ 2347 / 4096)
    (hb4 : 1 ≤ q4 → alpha ≤ 2491 / 4096)
    (hb5 : 1 ≤ q5 → alpha ≤ 2707 / 4096)
    (hb6 : 1 ≤ q6 → alpha ≤ 3031 / 4096) :
    q2 = 1 ∧ q3 = 0 ∧ q4 = 0 ∧ q5 = 0 ∧ q6 = 0 := by
  have hq2 : q2 = 1 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hq2odd
    have hge : 3 ≤ q2 := by omega
    have hmono := two_gap_bound_antitone_q2
      (oa := 7) (q1 := 4) (q2 := 3) (q2' := q2) hge (by norm_num)
    have h11 := oa_ge_eleven_of_q4_q2_three h1
      (le_trans hb2 hmono)
    omega
  refine ⟨hq2, ?_, ?_, ?_, ?_⟩ <;>
    by_contra hne
  · exact oa7_q3_pos_excluded h1 (hb3 (by omega))
  · exact oa7_q4_pos_excluded h1 (hb4 (by omega))
  · exact oa7_q5_pos_excluded h1 (hb5 (by omega))
  · exact oa7_q6_pos_excluded h1 (hb6 (by omega))

theorem oa8_rigid {alpha : ℝ} {q2 q3 q4 q5 q6 : ℕ}
    (h1 : 1 < alpha) (hq2odd : Odd q2)
    (hb2 : alpha ≤ (1 / 2 : ℝ) ^ 4
      + 2 * (1 / 2 : ℝ) ^ (4 + q2) * ((3 / 2 : ℝ) ^ 8 - 3 / 2))
    (hb3 : 1 ≤ q3 → alpha ≤ 6881 / 8192)
    (hb4 : 1 ≤ q4 → alpha ≤ 7169 / 8192)
    (hb5 : 1 ≤ q5 → alpha ≤ 7601 / 8192)
    (hb6 : 2 ≤ q6 → alpha ≤ 11881 / 16384) :
    q2 = 1 ∧ q3 = 0 ∧ q4 = 0 ∧ q5 = 0 ∧ q6 ≤ 1 := by
  have hq2 : q2 = 1 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hq2odd
    have hge : 3 ≤ q2 := by omega
    have hmono := two_gap_bound_antitone_q2
      (oa := 8) (q1 := 4) (q2 := 3) (q2' := q2) hge (by norm_num)
    have h11 := oa_ge_eleven_of_q4_q2_three h1
      (le_trans hb2 hmono)
    omega
  refine ⟨hq2, ?_, ?_, ?_, ?_⟩
  · by_contra hne
    exact oa8_q3_pos_excluded h1 (hb3 (by omega))
  · by_contra hne
    exact oa8_q4_pos_excluded h1 (hb4 (by omega))
  · by_contra hne
    exact oa8_q5_pos_excluded h1 (hb5 (by omega))
  · by_contra hne
    exact oa8_q6_ge_two_excluded h1 (hb6 (by omega))

end CollatzConjecture.MGapPricing
