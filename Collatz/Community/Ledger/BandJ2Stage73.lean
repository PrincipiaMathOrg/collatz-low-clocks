import Mathlib
import Collatz.Community.Ledger.BandJ2Stage72

/-! Stage73 lean-282e40ac071f DO NOT SUBMIT until stage72 verdict:
combined nonstrict corner packages for all d=1,2,3 at common
alpha,t,c with c at or below each hi2, in alpha*t < 1 form.
gap_other assembly, concrete predicate, persistence, gamma and
StepOnS are NOT established here. -/
namespace BandJ2Stage73

open BandJ2Stage61 BandJ2Stage71 BandJ2Stage72

theorem corner_packages_le_all {alpha t c : ℝ} (ht : 0 < t)
    (h1 : 1 < alpha) (h2 : alpha * t < 1)
    (hc1 : c ≤ 22 / 13 - (32 / 13) * t)
    (hc2 : c ≤ 50 / 47 - (64 / 47) * t)
    (hc3 : c ≤ 118 / 157 - (128 / 157) * t) :
    (gapACDE (-13 / 8) (1 / 4) (3 / 2) 1 alpha (alpha * t) (1 / t) c ≤ 0
      ∧ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
          (22 / 13 - (32 / 13) * t)
        ≤ gapDEAC (-3 / 2) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c)
    ∧ (gapACDE (-47 / 16) (1 / 4) (9 / 4) 1 alpha (alpha * t) (1 / t) c ≤ 0
      ∧ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
          (50 / 47 - (64 / 47) * t)
        ≤ gapDEAC (-21 / 8) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c)
    ∧ (gapACDE (-157 / 32) (1 / 4) (27 / 8) 1 alpha (alpha * t) (1 / t) c ≤ 0
      ∧ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t)
          (118 / 157 - (128 / 157) * t)
        ≤ gapDEAC (-69 / 16) (3 / 2) (1 / 4) (1 / 4) alpha (alpha * t) c) :=
  ⟨⟨(corner_package_le'_2_1 ht h1 h2 hc1).1,
    (corner_package_le'_2_1 ht h1 h2 hc1).2.1⟩,
   ⟨(corner_package_le'_2_2 ht h1 h2 hc2).1,
    (corner_package_le'_2_2 ht h1 h2 hc2).2.1⟩,
   ⟨(corner_package_le'_2_3 ht h1 h2 hc3).1,
    (corner_package_le'_2_3 ht h1 h2 hc3).2.1⟩⟩

end BandJ2Stage73
