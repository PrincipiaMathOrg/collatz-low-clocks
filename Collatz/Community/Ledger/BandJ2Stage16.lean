import Mathlib
import Collatz.Community.Ledger.BandJ2Stage12
import Collatz.Community.Ledger.BandJ2Stage13

/-! Stage16 draft lean-282e40ac071f DO NOT SUBMIT until stage14/15 verdicts:
concrete-alpha equality boundaries. Via stage12 alpha_eq_iff,
(1/2)^a = T*(2/3)^(m+2) gives alpha=(3/2)^(m+2)*(1/2)^a = T,
so T=16/9 and T=32/27 give the stage13 mixed equality patterns
at concrete alpha. Concrete CDEA predicate identification NOT in
this file; persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage16

open BandJ2Stage1 BandJ2Stage12 BandJ2Stage13

theorem mixed_eq_mid_concrete {m a : ℕ} (hm : 6 ≤ m)
    (heq : (1 / 2 : ℝ) ^ a = (16 / 9) * (2 / 3) ^ (m + 2)) :
    0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) = 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) = 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) < 0 := by
  have h : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a = 16 / 9 :=
    (alpha_eq_iff m a).mpr heq
  rw [h]
  exact mixed_band_eq_mid hm

theorem mixed_eq_low_concrete {m a : ℕ} (hm : 6 ≤ m)
    (heq : (1 / 2 : ℝ) ^ a = (32 / 27) * (2 / 3) ^ (m + 2)) :
    0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) = 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) = 0 := by
  have h : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a = 32 / 27 :=
    (alpha_eq_iff m a).mpr heq
  rw [h]
  exact mixed_band_eq_low hm

end BandJ2Stage16
