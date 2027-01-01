import Mathlib
import Collatz.Community.Ledger.BandJ2Stage68

/-! Stage69 lean-282e40ac071f DO NOT SUBMIT until stage68 verdict:
alpha < 1/t iff alpha*t < 1 for t > 0, and the stage68 corner
packages restated with the alpha*t < 1 hypothesis (the form in
which X = alpha*t bounds are usually supplied).  The
gap_other(hi2)<0 assembly, concrete predicate, persistence,
gamma and StepOnS are NOT established here. -/
namespace BandJ2Stage69

open BandJ2Stage61 BandJ2Stage68

theorem alpha_lt_inv_t_iff {alpha t : ℝ} (ht : 0 < t) :
    alpha < 1 / t ↔ alpha * t < 1 := by
  rw [lt_div_iff₀ ht]

theorem corner_package_2_1' {alpha t c : ℝ} (ht : 0 < t)
    (h1 : 1 < alpha) (h2 : alpha * t < 1)
    (hc : c < 22 / 13 - (32 / 13) * t) :
    gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c < 0
      ∧ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
          (22 / 13 - (32 / 13) * t)
        < gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2)
          alpha (alpha * t) (22 / 13 - (32 / 13) * t)
        < gapEACD (-13 / 8) (13 / 8) (5 / 4) (1 / 4) (1 / 4) (3 / 2)
          alpha (alpha * t) c :=
  corner_package_2_1 (ne_of_gt ht) h1
    ((alpha_lt_inv_t_iff ht).mpr h2) hc

theorem corner_package_2_2' {alpha t c : ℝ} (ht : 0 < t)
    (h1 : 1 < alpha) (h2 : alpha * t < 1)
    (hc : c < 50 / 47 - (64 / 47) * t) :
    gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c < 0
      ∧ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
          (50 / 47 - (64 / 47) * t)
        < gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4)
          alpha (alpha * t) (50 / 47 - (64 / 47) * t)
        < gapEACD (-47 / 16) (47 / 16) (7 / 8) (1 / 4) (1 / 4) (9 / 4)
          alpha (alpha * t) c :=
  corner_package_2_2 (ne_of_gt ht) h1
    ((alpha_lt_inv_t_iff ht).mpr h2) hc

theorem corner_package_2_3' {alpha t c : ℝ} (ht : 0 < t)
    (h1 : 1 < alpha) (h2 : alpha * t < 1)
    (hc : c < 118 / 157 - (128 / 157) * t) :
    gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c < 0
      ∧ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
          (118 / 157 - (128 / 157) * t)
        < gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c
      ∧ gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
          alpha (alpha * t) (118 / 157 - (128 / 157) * t)
        < gapEACD (-157 / 32) (157 / 32) (5 / 16) (1 / 4) (1 / 4) (27 / 8)
          alpha (alpha * t) c :=
  corner_package_2_3 (ne_of_gt ht) h1
    ((alpha_lt_inv_t_iff ht).mpr h2) hc

end BandJ2Stage69
