import Mathlib

/-!
E_s spectrum ratio: abstract core
(lean-c2361c2f0600, n-a901a2982c, staged slice).

With `q = 3 / 4` the averaging operator `A` in the note
has eigenvalues `lambda = (1 / 4) * z / (1 - (3 / 4) * z)`
for `|z| = 1`, and
  `|lambda|^2 = 1 / (25 - 24 * Re z)` in `[1 / 49, 1]`.
Parseval then writes `B_{s+1} / B_s` as a weighted average
of the `|lambda|^2` values, so the ratio lies in
`[1 / 49, 1]` and `E_s = 7 * B_{s+1} / B_s` lies in
`[1 / 7, 7]`.

This file formalizes exactly that abstract core: the
eigenvalue-modulus formula and range, the weighted-average
range, and the resulting `E` range.  The definitions of
`f_s`, `B_s`, the Parseval identification of the ratio as
such a weighted average, `B_s > 0`, and the `G2` limit in
the delegate goal are NOT formalized here and remain for a
later stage; no `E_s` statement about the concrete `B_s`
is asserted here.
-/

namespace Collatz.Community.Ledger.SpectrumRatioBound

/-- Eigenvalue modulus squared for
`lambda = (1 / 4) * z / (1 - (3 / 4) * z)`, `|z| = 1`:
`|lambda|^2 = 1 / (25 - 24 * Re z)`. -/
theorem normSq_lambda {z : ℂ} (hz : Complex.normSq z = 1) :
    Complex.normSq ((1 / 4 : ℂ) * z / (1 - (3 / 4 : ℂ) * z))
      = 1 / (25 - 24 * z.re) := by
  have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := hz
    rw [Complex.normSq_apply] at h
    nlinarith [h]
  have hre : -1 ≤ z.re ∧ z.re ≤ 1 := by
    constructor <;> nlinarith [hz', sq_nonneg z.im, sq_nonneg (z.re - 1),
      sq_nonneg (z.re + 1)]
  have hden : (0 : ℝ) < 25 - 24 * z.re := by nlinarith [hre.2]
  rw [Complex.normSq_div, Complex.normSq_mul]
  have hnum : Complex.normSq (1 / 4 : ℂ) = 1 / 16 := by
    norm_num [Complex.normSq_apply]
  have hdenSq :
      Complex.normSq (1 - (3 / 4 : ℂ) * z)
        = (25 - 24 * z.re) / 16 := by
    rw [Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im]
    nlinarith [hz']
  rw [hnum, hz, hdenSq]
  have hden' : (25 - 24 * z.re) ≠ 0 := ne_of_gt hden
  field_simp

/-- Range of the eigenvalue modulus squared:
`1 / (25 - 24 * x)` lies in `[1 / 49, 1]` for `x` in
`[-1, 1]` (here `x = Re z`, `|z| = 1`). -/
theorem inv_twentyfive_sub_mem {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) :
    1 / 49 ≤ 1 / (25 - 24 * x) ∧ 1 / (25 - 24 * x) ≤ 1 := by
  have h1 : (0 : ℝ) < 25 - 24 * x := by nlinarith [hx.2]
  have h2 : 25 - 24 * x ≤ 49 := by nlinarith [hx.1]
  constructor
  · exact one_div_le_one_div_of_le h1 h2
  · rw [div_le_one h1]
    nlinarith [hx.2]

theorem normSq_lambda_mem {z : ℂ} (hz : Complex.normSq z = 1) :
    1 / 49 ≤ Complex.normSq ((1 / 4 : ℂ) * z / (1 - (3 / 4 : ℂ) * z))
      ∧ Complex.normSq ((1 / 4 : ℂ) * z / (1 - (3 / 4 : ℂ) * z))
        ≤ 1 := by
  have hz' : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := hz
    rw [Complex.normSq_apply] at h
    nlinarith [h]
  have hre : -1 ≤ z.re ∧ z.re ≤ 1 := by
    constructor <;> nlinarith [hz', sq_nonneg z.im, sq_nonneg (z.re - 1),
      sq_nonneg (z.re + 1)]
  rw [normSq_lambda hz]
  exact inv_twentyfive_sub_mem hre

/-- Weighted-average core: a weighted average (nonnegative
weights, positive total) of values in `[1 / 49, 1]` lies
in `[1 / 49, 1]`.  This is the Parseval step shape for
`B_{s+1} / B_s`, with the identification itself external. -/
theorem weighted_average_mem {ι : Type*} (s : Finset ι)
    (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hr : ∀ i ∈ s, 1 / 49 ≤ r i ∧ r i ≤ 1)
    (hW : 0 < ∑ i ∈ s, w i) :
    1 / 49 ≤ (∑ i ∈ s, w i * r i) / (∑ i ∈ s, w i)
      ∧ (∑ i ∈ s, w i * r i) / (∑ i ∈ s, w i) ≤ 1 := by
  have hlow : (∑ i ∈ s, w i) / 49 ≤ ∑ i ∈ s, w i * r i := by
    have h : ∑ i ∈ s, w i * (1 / 49) ≤ ∑ i ∈ s, w i * r i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hr i hi).1 (hw i hi)
    have heq : ∑ i ∈ s, w i * (1 / 49) = (∑ i ∈ s, w i) / 49 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [← heq]
    exact h
  have hhigh : ∑ i ∈ s, w i * r i ≤ ∑ i ∈ s, w i := by
    have h : ∑ i ∈ s, w i * r i ≤ ∑ i ∈ s, w i * 1 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hr i hi).2 (hw i hi)
    simpa using h
  constructor
  · rw [le_div_iff₀ hW]
    nlinarith [hlow]
  · rw [div_le_one hW]
    exact hhigh

/-- Resulting `E` range: `E = 7 * ratio` with
`ratio` in `[1 / 49, 1]` gives `E` in `[1 / 7, 7]`. -/
theorem seven_mul_mem {ratio : ℝ}
    (h : 1 / 49 ≤ ratio ∧ ratio ≤ 1) :
    1 / 7 ≤ 7 * ratio ∧ 7 * ratio ≤ 7 := by
  constructor <;> nlinarith [h.1, h.2]

/-- Packaged abstract `E_s` bound: given the Parseval
identification `E = 7 * (weighted average of eigenvalue
modulus squares)` as a hypothesis, `E` lies in `[1 / 7, 7]`.
The identification and `B_s > 0` remain external. -/
theorem spectrum_E_mem {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (z : ι → ℂ) (E : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∀ i ∈ s, Complex.normSq (z i) = 1)
    (hW : 0 < ∑ i ∈ s, w i)
    (hE : E = 7 * ((∑ i ∈ s, w i
        * Complex.normSq ((1 / 4 : ℂ) * z i
            / (1 - (3 / 4 : ℂ) * z i)))
      / (∑ i ∈ s, w i))) :
    1 / 7 ≤ E ∧ E ≤ 7 := by
  rw [hE]
  apply seven_mul_mem
  apply weighted_average_mem s w _ hw _ hW
  intro i hi
  exact normSq_lambda_mem (hz i hi)

end Collatz.Community.Ledger.SpectrumRatioBound
