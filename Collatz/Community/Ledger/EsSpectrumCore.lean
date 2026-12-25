import Mathlib

/-!
# E_s spectrum bound: abstract core

Part `lean-c2361c2f0600`.  Eigenvalues of the averaging operator
`A` are `λ(z) = (1/4) z / (1 - (3/4) z)` for `|z| = 1`, with
`|λ(z)|^2 = 1 / (25 - 24 Re z) ∈ [1/49, 1]`.  Hence, once Parseval
identifies `B_{s+1} / B_s` as a spectral average in `[1/49, 1]`,
`E_s = 7 B_{s+1} / B_s ∈ [1/7, 7]`.  This feeds
`S_s(h) ≤ 0.15 → E_s ≤ 9/7 → ρ = 9/49` Shield `Q(B)` at
`Row314ResidualBuyerRank.rank` toward `noDivergentOrbit` /
`noNontrivialCycle` (note `n-a901a2982c`).

Explicit remaining, not proved here: the Parseval identification
of `B_{s+1} / B_s`, the definitions of `f_s, B_s` on the finite
groups, and the `G2` rational-twist limit.  Collatz is not proved.
-/

namespace EsSpectrumCore

/-- Eigenvalue of the averaging operator at frequency `z`. -/
noncomputable def eig (z : ℂ) : ℂ := (1 / 4 : ℂ) * z / (1 - (3 / 4 : ℂ) * z)

/-- Exact modulus identity on the unit circle. -/
theorem normSq_eig (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (eig z) = 1 / (25 - 24 * z.re) := by
  have hre : z.re ^ 2 + z.im ^ 2 = 1 := by
    unfold Complex.normSq at hz; simpa [pow_two] using hz
  have hden : (25 : ℝ) - 24 * z.re ≠ 0 := by
    nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
  have hnum : Complex.normSq ((1 / 4 : ℂ) * z) = 1 / 16 := by
    rw [Complex.normSq_mul, hz]
    norm_num [Complex.normSq]
  have hden2 : Complex.normSq (1 - (3 / 4 : ℂ) * z) = (25 - 24 * z.re) / 16 := by
    simp [Complex.normSq_apply]
    nlinarith [hre]
  unfold eig
  rw [Complex.normSq_div, hnum, hden2]
  field_simp

/-- Spectral bound: `|λ(z)|^2 ∈ [1/49, 1]` on the unit circle. -/
theorem normSq_eig_mem (z : ℂ) (hz : Complex.normSq z = 1) :
    1 / 49 ≤ Complex.normSq (eig z) ∧ Complex.normSq (eig z) ≤ 1 := by
  have hre : z.re ^ 2 + z.im ^ 2 = 1 := by
    unfold Complex.normSq at hz; simpa [pow_two] using hz
  have h1 : -1 ≤ z.re := by nlinarith [sq_nonneg (z.re + 1), sq_nonneg z.im]
  have h2 : z.re ≤ 1 := by nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
  rw [normSq_eig z hz]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  · rw [div_le_one (by linarith)]
    linarith

/-- `E = 7 B' / B ∈ [1/7, 7]` from a spectral ratio in `[1/49, 1]`. -/
theorem E_mem (B B' : ℝ) (hB : 0 < B) (hlo : B / 49 ≤ B') (hhi : B' ≤ B) :
    1 / 7 ≤ 7 * B' / B ∧ 7 * B' / B ≤ 7 := by
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hB]; linarith
  · rw [div_le_iff₀ hB]; linarith

/-- The averaging weights are a probability kernel in the limit:
finite partial sums are `1 - (3/4)^k`. -/
theorem alpha_sum (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / 4 : ℝ) * (3 / 4) ^ i = 1 - (3 / 4) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Mean-square positivity: a finite mean of squared moduli with
one nonzero term is positive (the `B_s > 0` mechanism). -/
theorem mean_normSq_pos {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hf : f i₀ ≠ 0) :
    0 < ∑ i ∈ s, Complex.normSq (f i) := by
  apply Finset.sum_pos'
  · intro i _
    exact Complex.normSq_nonneg _
  · exact ⟨i₀, hi₀, Complex.normSq_pos.mpr hf⟩

end EsSpectrumCore
