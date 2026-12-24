import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage1

/-! Fc012CorrectedStage2 for lean-b5a0e173fb47: pair weighted-average
upper bound, the core of corrected hid_le (consumer lean-0f0d6887cae1).
For a partner index i whose ACDE slope Sa is negative and DEAC slope
Sd is positive, at every c the minimum gap is at most the weighted
average of the two affine gaps with weights cancelling c, namely
(Sd*Ia - Sa*Id)/(Sd - Sa) where Ia, Id are the intercepts. Hence
Epeak <= that pair average. Later stages identify the pair average
at i = s+2 with F_r and at i = s with F_s and supply the slope signs;
the equality E = F_r/F_s is FALSE and is not claimed. -/
namespace Fc012CorrectedStage2

open Fc012CorrectedStage1

/-- Generic: min of two affine functions with slopes Sa < 0 < Sd is
at most their c-cancelling weighted average. -/
theorem min_affine_le_pairAvg {Sa Sd Ia Id c : ℝ}
    (hSa : Sa < 0) (hSd : 0 < Sd) :
    min (Sa * c + Ia) (Sd * c + Id)
      ≤ (Sd * Ia - Sa * Id) / (Sd - Sa) := by
  have hden : (0 : ℝ) < Sd - Sa := by linarith
  have hw1 : (0 : ℝ) ≤ Sd / (Sd - Sa) :=
    div_nonneg hSd.le hden.le
  have hw2 : (0 : ℝ) ≤ -Sa / (Sd - Sa) :=
    div_nonneg (by linarith) hden.le
  have hsum : Sd / (Sd - Sa) + -Sa / (Sd - Sa) = 1 := by
    field_simp
    ring
  have havg : Sd / (Sd - Sa) * (Sa * c + Ia)
      + -Sa / (Sd - Sa) * (Sd * c + Id)
      = (Sd * Ia - Sa * Id) / (Sd - Sa) := by
    field_simp
    ring
  rcases le_total (Sa * c + Ia) (Sd * c + Id) with h | h
  · rw [min_eq_left h]
    have : Sd / (Sd - Sa) * (Sa * c + Ia)
        + -Sa / (Sd - Sa) * (Sa * c + Ia)
        ≤ Sd / (Sd - Sa) * (Sa * c + Ia)
        + -Sa / (Sd - Sa) * (Sd * c + Id) :=
      by have h' := mul_le_mul_of_nonneg_left h hw2; linarith
    rw [← add_mul, hsum, one_mul, havg] at this
    exact this
  · rw [min_eq_right h]
    have : Sd / (Sd - Sa) * (Sd * c + Id)
        + -Sa / (Sd - Sa) * (Sd * c + Id)
        ≤ Sd / (Sd - Sa) * (Sa * c + Ia)
        + -Sa / (Sd - Sa) * (Sd * c + Id) := by
      have h' : Sd / (Sd - Sa) * (Sd * c + Id)
          ≤ Sd / (Sd - Sa) * (Sa * c + Ia) :=
        mul_le_mul_of_nonneg_left h hw1
      linarith
    rw [← add_mul, hsum, one_mul, havg] at this
    exact this

/-- Pair average of ACDE (o=0) and DEAC (o=1) gaps at index i. -/
noncomputable def pairAvg (s delta t i : ℕ) : ℝ :=
  (gapAlpha s delta t i 1 * gapBeta s delta t i 0
    - gapAlpha s delta t i 0 * gapBeta s delta t i 1)
    / (gapAlpha s delta t i 1 - gapAlpha s delta t i 0)

/-- Epeak is at most the pair average at any admissible i with
ACDE slope negative and DEAC slope positive. -/
theorem Epeak_le_pairAvg {s delta t i : ℕ}
    (hi : i ≤ min (s + 2) (s + 2 + t))
    (hSa : gapAlpha s delta t i 0 < 0)
    (hSd : 0 < gapAlpha s delta t i 1) :
    Epeak s delta t ≤ pairAvg s delta t i := by
  apply Epeak_le_of_forall
  intro c _ _
  have h0 : minGap s delta t c ≤ gap s delta t i 0 c :=
    minGap_le_gap hi (by norm_num) c
  have h1 : minGap s delta t c ≤ gap s delta t i 1 c :=
    minGap_le_gap hi (by norm_num) c
  refine le_trans (le_min h0 h1) ?_
  unfold gap pairAvg
  exact min_affine_le_pairAvg hSa hSd

end Fc012CorrectedStage2
