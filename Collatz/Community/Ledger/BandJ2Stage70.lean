import Mathlib
import Collatz.Community.Ledger.BandJ2Stage69

/-! Stage70 lean-282e40ac071f DO NOT SUBMIT until stage69 verdict:
nonstrict corner packages: c <= hi2 (boundary included, ACDE
gap = 0 at hi2 by stage62 root identities) for 1 < alpha < 1/t.
gap_other assembly, concrete predicate, persistence, gamma and
StepOnS are NOT established here. -/
namespace BandJ2Stage70

open BandJ2Stage61 BandJ2Stage62 BandJ2Stage68

theorem corner_package_le_2_1 {alpha t c : ℝ} (ht : t ≠ 0)
    (h1 : 1 < alpha) (h2 : alpha < 1 / t) (hc : c ≤ 22 / 13 - (32 / 13) * t) :
    gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c ≤ 0
      ∧ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        ≤ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2)
          alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        ≤ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2)
          alpha (alpha * t) c := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact ⟨le_of_eq (gapACDE_2_1_root alpha t ht), le_rfl, le_rfl⟩
  · have h := corner_package_2_1 ht h1 h2 hlt
    exact ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2⟩

theorem corner_package_le_2_2 {alpha t c : ℝ} (ht : t ≠ 0)
    (h1 : 1 < alpha) (h2 : alpha < 1 / t) (hc : c ≤ 50 / 47 - (64 / 47) * t) :
    gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c ≤ 0
      ∧ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        ≤ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4)
          alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        ≤ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4)
          alpha (alpha * t) c := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact ⟨le_of_eq (gapACDE_2_2_root alpha t ht), le_rfl, le_rfl⟩
  · have h := corner_package_2_2 ht h1 h2 hlt
    exact ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2⟩

theorem corner_package_le_2_3 {alpha t c : ℝ} (ht : t ≠ 0)
    (h1 : 1 < alpha) (h2 : alpha < 1 / t) (hc : c ≤ 118 / 157 - (128 / 157) * t) :
    gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c ≤ 0
      ∧ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        ≤ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
          alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        ≤ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
          alpha (alpha * t) c := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact ⟨le_of_eq (gapACDE_2_3_root alpha t ht), le_rfl, le_rfl⟩
  · have h := corner_package_2_3 ht h1 h2 hlt
    exact ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2⟩

end BandJ2Stage70
