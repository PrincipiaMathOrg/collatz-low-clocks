import Mathlib

/- Shield wavelet obstruction, second staged slice
(part lean-c89d22e225c7), deepening the landed
ShieldWaveletCore remainder.

New here: the six envelope values `(3/4)^d`,
`d = (1,2,3,0,1,0)`, sum to exactly `287 / 64` with mean
exactly `287 / 384` (the stated projection factor), the
minimum envelope value is `27 / 64`, the phase-11 excess
over one is exactly `348029 / 16777216`, the envelope
`(3/4)^d` is strictly decreasing in `d` and tends to
zero, and quantitatively any contraction factor `kappa`
with `TF <= kappa * normF`, `normF <= 1` and
`TF >= 17125245 / 16777216` satisfies
`kappa >= 17125245 / 16777216 > 1`.

NOT established here: the operator `T` on unit residues,
the spaces `X_k`, existence of norm-one `F` in every
`X_k`, the restricted sup-norm limit, or any transfer to
noDivergentOrbit or noNontrivialCycle.  Collatz is not
proved. -/

namespace CollatzConjecture.ShieldWaveletSecondCore

/-- Envelope sum is exactly `287 / 64`. -/
theorem envelope_sum :
    (3 / 4 : ℝ) ^ 1 + (3 / 4 : ℝ) ^ 2 + (3 / 4 : ℝ) ^ 3
      + (3 / 4 : ℝ) ^ 0 + (3 / 4 : ℝ) ^ 1 + (3 / 4 : ℝ) ^ 0
    = 287 / 64 := by norm_num

/-- Envelope mean is exactly `287 / 384`. -/
theorem envelope_mean :
    ((3 / 4 : ℝ) ^ 1 + (3 / 4 : ℝ) ^ 2 + (3 / 4 : ℝ) ^ 3
      + (3 / 4 : ℝ) ^ 0 + (3 / 4 : ℝ) ^ 1 + (3 / 4 : ℝ) ^ 0) / 6
    = 287 / 384 := by norm_num

/-- Minimum envelope value among the six phases. -/
theorem envelope_min :
    (27 / 64 : ℝ) ≤ (3 / 4) ^ 1 ∧ (27 / 64 : ℝ) ≤ (3 / 4) ^ 2
      ∧ (27 / 64 : ℝ) = (3 / 4) ^ 3 ∧ (27 / 64 : ℝ) ≤ (3 / 4) ^ 0 := by
  norm_num

/-- Phase-11 excess over one, exact. -/
theorem phase11_excess :
    (17125245 : ℝ) / 16777216 - 1 = 348029 / 16777216 := by
  norm_num

/-- Phase-5 excess over one, exact. -/
theorem phase5_excess :
    (492 : ℝ) / 481 - 1 = 11 / 481 := by norm_num

/-- Envelope is strictly decreasing in the exponent. -/
theorem envelope_strictAnti {d e : ℕ} (h : d < e) :
    (3 / 4 : ℝ) ^ e < (3 / 4) ^ d := by
  obtain ⟨k, hk⟩ : ∃ k, e = d + (k + 1) := ⟨e - d - 1, by omega⟩
  rw [hk, pow_add]
  have hpos : (0 : ℝ) < (3 / 4) ^ d := by positivity
  have hlt : (3 / 4 : ℝ) ^ (k + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  calc (3 / 4 : ℝ) ^ d * (3 / 4) ^ (k + 1)
      < (3 / 4) ^ d * 1 :=
        mul_lt_mul_of_pos_left hlt hpos
    _ = (3 / 4) ^ d := mul_one _

/-- Envelope tends to zero in the exponent. -/
theorem envelope_tendsto_zero :
    Filter.Tendsto (fun d : ℕ => (3 / 4 : ℝ) ^ d)
      Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Quantitative contraction bound: any factor `kappa`
dominating `TF` at norm at most one is at least the
phase-11 constant, hence above one. -/
theorem contraction_factor_ge {TF normF kappa : ℝ}
    (hTF : (17125245 : ℝ) / 16777216 ≤ TF)
    (hnorm : normF ≤ 1) (hnorm0 : 0 ≤ normF)
    (hk : TF ≤ kappa * normF) :
    (17125245 : ℝ) / 16777216 ≤ kappa ∧ 1 < kappa := by
  have hkappa0 : 0 ≤ kappa := by
    by_contra hneg
    push_neg at hneg
    have : kappa * normF ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) hnorm0
    have hc : (0 : ℝ) < 17125245 / 16777216 := by norm_num
    linarith
  have hle : kappa * normF ≤ kappa * 1 :=
    mul_le_mul_of_nonneg_left hnorm hkappa0
  constructor <;> linarith [hTF, hk, hle]

end CollatzConjecture.ShieldWaveletSecondCore
