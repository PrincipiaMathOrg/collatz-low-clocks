import Mathlib
import Collatz.Community.Ledger.FirstDifferLoss

/-!
# Lambda good-mass floor + statewise sup=1 witness arithmetic
(delegate lean-dbd91fbda6d0)

Source: thinking-c note n-5a9934f2cd (uniform two-differ block ratio
`rho` is false statewise, sup over states `= 1`; iterability needs a
good-mass floor `Lambda(law) > 0`), coordinator audit n-02f86b86d8.
Abstract finite statements only; census numbers (`Lambda_T20` etc.)
are NOT formalized here. `p` real with `1/2 < p < 1` where needed
(in the application `p = log_3 2`, so `2*p - 1 > 0`).

Proved in full:
(1) Loss fractions from `FirstDifferLoss.differ_loss_*`:
    `g = 0`: loss fraction `(2*p-1)*(m+1-p)/m`, which is
    `>= 2*p-1` and equals `(2*p-1)*(1 + (1-p)/m)` (so it tends to
    `2*p-1` as `m -> infinity`, stated in the delegate's finite form);
    `g <= -1`: loss fraction `(2*p-1)/m`;
    `g >= 1`: loss fraction `0`.
(2) `mu_pos_of_gt`: `mu > v*p` implies `mu - j*p > 0` for `j <= v`
    (equal-step `mu` drop at most `p` per step, guaranteed survival).
(3) `weighted_mean_le`: abstract Lambda floor. Finite states `s`
    with nonnegative weights `w`, total `W = sum_s w > 0`, per-state
    ratios `r_i <= 1`, and a good subset `t ⊆ s` with
    `r_i <= 1 - l_i` on `t`: the weighted mean ratio is
    `<= 1 - (sum_{i in t} w_i * l_i) / W`.
(4) `witness_arith`: `v >= L` and `mu > L*p` imply `v - j >= 1`
    for `j < L` and `mu - j*p > 0` for `j <= L` (the arithmetic
    behind the sup=1 witness family).

Not claimed: census/`Lambda_T20` numbers, uniform `rho`, Lambda
drift/potential, `L_I` tail bound, S cover / StepOnS, pointwise
`Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.LambdaFloor

open CollatzConjecture.PairTiltRatios
open CollatzConjecture.FirstDifferLoss

/-- (1a) `g = 0` loss fraction, exact form and bounds:
`(2*p-1)*(m+1-p)/m = (2*p-1)*(1 + (1-p)/m) >= 2*p-1`. -/
theorem loss_frac_zero {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (hm : 0 < m) :
    (2 * p - 1) * (m + 1 - p) / m = (2 * p - 1) * (1 + (1 - p) / m)
      ∧ 2 * p - 1 ≤ (2 * p - 1) * (m + 1 - p) / m := by
  constructor
  · field_simp
    ring
  · rw [le_div_iff₀ hm]
    have h1 : (0 : ℝ) ≤ 1 - p := by linarith
    have h2 : (0 : ℝ) < 2 * p - 1 := by linarith
    nlinarith [mul_nonneg (le_of_lt h2) h1]

/-- (1b) `g <= -1` loss fraction is `(2*p-1)/m`, from the landed
`differ_loss_neg` divided by `m`. -/
theorem loss_frac_neg {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (g : ℤ) (hg : g ≤ -1) (hm : 0 < m) :
    1 - tiltQ p / 2 * ((m + 1 - p) * Real.exp (-tiltLam p / 2)
      + (m - p) * Real.exp (tiltLam p / 2)) / m = (2 * p - 1) / m := by
  have h := differ_loss_neg hp1 hp2 g hg hm
  have hm' : m ≠ 0 := ne_of_gt hm
  field_simp at h ⊢
  linarith [h]

/-- (1c) `g = 0` loss fraction in ratio form, from `differ_loss_zero`
divided by `m`, with the `>= 2*p-1` bound. -/
theorem loss_frac_zero_ratio {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (hm : 0 < m) :
    1 - tiltQ p / 2 * ((m + 1 - p) + (m - p))
        * Real.exp (-tiltLam p / 2) / m
      = (2 * p - 1) * (m + 1 - p) / m
    ∧ 2 * p - 1 ≤ 1 - tiltQ p / 2 * ((m + 1 - p) + (m - p))
        * Real.exp (-tiltLam p / 2) / m := by
  have h := differ_loss_zero hp1 hp2 hm
  have hm' : m ≠ 0 := ne_of_gt hm
  have heq : 1 - tiltQ p / 2 * ((m + 1 - p) + (m - p))
        * Real.exp (-tiltLam p / 2) / m
      = (2 * p - 1) * (m + 1 - p) / m := by
    field_simp at h ⊢
    linarith [h]
  exact ⟨heq, heq ▸ (loss_frac_zero hp1 hp2 hm).2⟩

/-- (1d) `g >= 1` loss fraction is `0`, from `differ_loss_pos`. -/
theorem loss_frac_pos {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (g : ℤ) (hg : 1 ≤ g) (hm : 0 < m) :
    1 - tiltQ p / 2 * ((m + 1 - p) * Real.exp (tiltLam p / 2)
      + (m - p) * Real.exp (-tiltLam p / 2)) / m = 0 := by
  have h := differ_loss_pos hp1 hp2 g hg hm
  have hm' : m ≠ 0 := ne_of_gt hm
  field_simp at h ⊢
  linarith [h]

/-- (2) Guaranteed survival: `mu > v*p` implies `mu - j*p > 0`
for every `j <= v` (with `p >= 0`). -/
theorem mu_pos_of_gt {p mu : ℝ} (hp : 0 ≤ p) {v j : ℕ}
    (hmu : (v : ℝ) * p < mu) (hj : j ≤ v) :
    0 < mu - (j : ℝ) * p := by
  have hjp : (j : ℝ) * p ≤ (v : ℝ) * p :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp
  linarith

/-- (3) Abstract Lambda floor: weighted mean ratio over finite
states `s` with nonnegative weights, ratios `<= 1`, and a good
subset `t ⊆ s` where `r_i <= 1 - l_i`, is at most
`1 - (sum_{i in t} w_i * l_i) / (sum_{i in s} w_i)`. -/
theorem weighted_mean_le {ι : Type*} [DecidableEq ι] (s t : Finset ι) (hts : t ⊆ s)
    (w r l : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, r i ≤ 1)
    (hl : ∀ i ∈ t, r i ≤ 1 - l i)
    (hW : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * r i) / (∑ i ∈ s, w i)
      ≤ 1 - (∑ i ∈ t, w i * l i) / (∑ i ∈ s, w i) := by
  have key : (∑ i ∈ s, w i * r i) + (∑ i ∈ t, w i * l i)
      ≤ ∑ i ∈ s, w i := by
    have hsplit := Finset.sum_sdiff hts (f := fun i => w i * r i)
    have hsplitw := Finset.sum_sdiff hts (f := fun i => w i)
    have ht : (∑ i ∈ t, w i * r i) + (∑ i ∈ t, w i * l i)
        ≤ ∑ i ∈ t, w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have hwi : 0 ≤ w i := hw i (hts hi)
      have hli := hl i hi
      nlinarith [mul_le_mul_of_nonneg_left hli hwi]
    have hsd : (∑ i ∈ s \ t, w i * r i) ≤ ∑ i ∈ s \ t, w i := by
      apply Finset.sum_le_sum
      intro i hi
      have his : i ∈ s := (Finset.mem_sdiff.mp hi).1
      have hwi : 0 ≤ w i := hw i his
      have hri := hr i his
      nlinarith [mul_le_mul_of_nonneg_left hri hwi]
    linarith [hsplit, hsplitw, ht, hsd]
  rw [div_le_iff₀ hW]
  have hW' : (∑ i ∈ s, w i) ≠ 0 := ne_of_gt hW
  field_simp
  linarith [key]

/-- (4) Sup=1 witness arithmetic: `v >= L` and `mu > L*p` imply
`v - j >= 1` for `j < L` and `mu - j*p > 0` for `j <= L`. -/
theorem witness_arith {p mu : ℝ} (hp : 0 ≤ p) {v L : ℕ}
    (hv : L ≤ v) (hmu : (L : ℝ) * p < mu) :
    (∀ j : ℕ, j < L → 1 ≤ v - j)
      ∧ (∀ j : ℕ, j ≤ L → 0 < mu - (j : ℝ) * p) := by
  constructor
  · intro j hj
    omega
  · intro j hj
    exact mu_pos_of_gt hp hmu hj

#print axioms loss_frac_zero
#print axioms loss_frac_neg
#print axioms loss_frac_zero_ratio
#print axioms loss_frac_pos
#print axioms mu_pos_of_gt
#print axioms weighted_mean_le
#print axioms witness_arith

end CollatzConjecture.LambdaFloor
