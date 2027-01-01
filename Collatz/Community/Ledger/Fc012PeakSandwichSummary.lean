import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage15

/-! Fc012PeakSandwichSummary for lean-0f0d6887cae1: packaging of the
landed Fc012Corrected chain. (1) Exact pair identities for F_r and
F_s (Stage3). (2) General upper bound: s >= 4, delta >= 2, any t,
Epeak s delta t <= 5/8 - (2/3)^s (Stage14, split U >= 3V/2 vs
U < 3V/2), plus the scaled cap form. (3) Sandwich at delta = 2,
t = 2s for s >= 16 (Stage15):
(2/3)^s <= 5/8 - Epeak s 2 (2s) <= 4*(2/3)^s.
Conditional on the Stage1 Epeak definition; equality hid is FALSE
and not claimed; Gamma and concrete E_peak identification are NOT
established. Collatz not proved. -/
namespace Fc012PeakSandwichSummary

open Fc012CorrectedStage1 Fc012CorrectedStage3

theorem Fr_formula (U V : ℝ) :
    Fr U V = (5 * V - 12) * (U * V - 1)
      / (V * (8 * U * V - 9 * V - 4)) := rfl

theorem Fs_formula (U V w : ℝ) :
    Fs U V w = 3 * (4 * w - 1) * (U * V - 1) * (U * V * w - 1)
      / (V * (5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1)) := rfl

theorem pairAvg_r {U V w : ℝ} (hV : V ≠ 0)
    (hden : (2 * U - 1) / 4 - 2 * U * w + 9 * w / 4 - (1 - w) / V
      - (2 - 3 * U / 2) ≠ 0)
    (hFr : V * (8 * U * V - 9 * V - 4) ≠ 0) :
    (((2 * U - 1) / 4 - 2 * U * w + 9 * w / 4 - (1 - w) / V) * (4 - 3 / V)
      - (2 - 3 * U / 2) * (-1 / 2 - 1 / V + 9 * w / 2 - 2 * w / V))
      / ((2 * U - 1) / 4 - 2 * U * w + 9 * w / 4 - (1 - w) / V
        - (2 - 3 * U / 2))
      = Fr U V :=
  pairAvg_r_eq_Fr hV hden hFr

theorem pairAvg_s {U V w : ℝ} (hV : V ≠ 0)
    (hden : (2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V
      - (-(6 * U + 1) / 4 + 3 * U * w + 1) ≠ 0)
    (hFs : V * (5 * U * V * w - 2 * U * V - V * w + V - 4 * w + 1) ≠ 0) :
    (((2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V)
        * (3 / 2 + 6 * w * U - 3 / V)
      - (-(6 * U + 1) / 4 + 3 * U * w + 1)
        * (-1 / 2 - 1 / V + 2 * w + 4 * w / V))
      / ((2 * U - 1) / 4 - 2 * U * w + w - (1 - 4 * w) / V
        - (-(6 * U + 1) / 4 + 3 * U * w + 1))
      = Fs U V w :=
  pairAvg_s_eq_Fs hV hden hFs

theorem Epeak_le_two_thirds {s delta t : ℕ} (hs : 4 ≤ s)
    (hd : 2 ≤ delta) :
    Epeak s delta t ≤ 5 / 8 - (2 / 3 : ℝ) ^ s := by
  have h : Epeak s delta t ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s :=
    Fc012CorrectedStage14.Epeak_le (t := t) hs hd
  have heq : (2 / 3 : ℝ) ^ s = 1 / (3 / 2 : ℝ) ^ s := by
    rw [div_pow, div_pow, one_div_div]
  rw [heq]
  exact h

theorem Epeak_cap_mul {s delta t : ℕ} (hs : 4 ≤ s)
    (hd : 2 ≤ delta) :
    Epeak s delta t * (3 / 2 : ℝ) ^ s
      ≤ 5 / 8 * (3 / 2 : ℝ) ^ s - 1 := by
  have h : Epeak s delta t ≤ 5 / 8 - (2 / 3 : ℝ) ^ s :=
    Epeak_le_two_thirds (t := t) hs hd
  have hV : (0 : ℝ) < (3 / 2 : ℝ) ^ s := by positivity
  have hmul := mul_le_mul_of_nonneg_right h hV.le
  have heq : (5 / 8 - (2 / 3 : ℝ) ^ s) * (3 / 2 : ℝ) ^ s
      = 5 / 8 * (3 / 2 : ℝ) ^ s - 1 := by
    rw [sub_mul]
    congr 1
    rw [← mul_pow]
    norm_num
  rw [heq] at hmul
  exact hmul

theorem Epeak_sandwich_summary {s : ℕ} (hs : 16 ≤ s) :
    5 / 8 - 4 * (2 / 3 : ℝ) ^ s ≤ Epeak s 2 (2 * s)
      ∧ Epeak s 2 (2 * s) ≤ 5 / 8 - (2 / 3 : ℝ) ^ s
      ∧ (2 / 3 : ℝ) ^ s ≤ 5 / 8 - Epeak s 2 (2 * s)
      ∧ 5 / 8 - Epeak s 2 (2 * s) ≤ 4 * (2 / 3 : ℝ) ^ s :=
  Fc012CorrectedStage15.Epeak_sandwich_two_thirds hs

end Fc012PeakSandwichSummary
