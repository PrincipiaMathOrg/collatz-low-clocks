import Mathlib

/- Quantitative survival to quadratic width, staged abstract core
(part lean-8210f89b03c2).

Abstract forms of the steps named in the part, with the physical
inputs as explicit hypotheses:

* uniformization: a per-edge tail bound `C / sqrt d` over `N`
  translated edges sums to at most `N * C / sqrt d`;
* coset loss: losing at most `2^15` from a count leaves the stated
  remainder bound;
* quadratic envelope: separate `N^2` and `g+1` bounds with a common
  constant combine into `H <= A * (N^2 + g + 1)`;
* median upper: the squared form `L^2 * d <= (1+V)^2` of the uniform
  `(1+V)/sqrt d` upper, together with a lower bound
  `L >= c / (N+g+1)` and `1+V <= K`, gives
  `d <= (K/c)^2 * (N+g+1)^2`;
* retune: a coprime retuning factor has a Bezout inverse, so a coset
  can be retained after retuning by `D = 2^15 * 3^(217+g)` against
  any modulus coprime to `D`;
* three ports: three bounds of `X` combine to `3X`, and the old
  tariff `2^g` is monotone in `g`.

NOT established here: the fixed affine-pair `O(1/sqrt d)` tail itself,
WalletCyclicRuns.card identification, the original 5049 coset, the
actual `2^g` tariff identification, the physical lower median /
exponential barrier, and any transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.QuadraticWidthSurvivalCore

/-- Uniformization over a finset of translated edges. -/
theorem uniform_sum_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (C : ℝ) (h : ∀ i ∈ s, f i ≤ C) :
    ∑ i ∈ s, f i ≤ s.card * C := by
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, C := Finset.sum_le_sum h
    _ = s.card * C := by simp

/-- Per-edge `C / sqrt d` tail, uniformized over `N` edges. -/
theorem tail_uniform {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (C d : ℝ) (h : ∀ i ∈ s, f i ≤ C / Real.sqrt d) :
    ∑ i ∈ s, f i ≤ s.card * (C / Real.sqrt d) :=
  uniform_sum_bound s f _ h

/-- Losing at most `2^15` from a count. -/
theorem coset_loss (total lost : ℝ) (h : lost ≤ 2 ^ 15) :
    total - 2 ^ 15 ≤ total - lost := by linarith

/-- Separate quadratic and grade bounds with a common constant
combine into the quadratic-width envelope. -/
theorem quadratic_envelope {H A N g a b : ℝ}
    (ha : a ≤ A) (hb : b ≤ A) (_hA : 0 ≤ A)
    (hN : 0 ≤ N ^ 2) (hg : 0 ≤ g + 1)
    (hH : H ≤ a * N ^ 2 + b * (g + 1)) :
    H ≤ A * (N ^ 2 + g + 1) := by
  have h1 : a * N ^ 2 ≤ A * N ^ 2 :=
    mul_le_mul_of_nonneg_right ha hN
  have h2 : b * (g + 1) ≤ A * (g + 1) :=
    mul_le_mul_of_nonneg_right hb hg
  nlinarith [hH, h1, h2]

/-- Median upper from the squared uniform hypothesis.  `L^2 * d <=
(1+V)^2` is the squared form of `L <= (1+V) / sqrt d`. -/
theorem median_upper {d L V K c N g : ℝ}
    (hc : 0 < c) (hM : 0 < N + g + 1) (hd : 0 ≤ d)
    (hL : c / (N + g + 1) ≤ L)
    (hV0 : 0 ≤ 1 + V) (hV : 1 + V ≤ K) (hK : 0 ≤ K)
    (hupper : L ^ 2 * d ≤ (1 + V) ^ 2) :
    d ≤ (K / c) ^ 2 * (N + g + 1) ^ 2 := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h1 : (c / (N + g + 1)) ^ 2 * d ≤ L ^ 2 * d := by
    apply mul_le_mul_of_nonneg_right _ hd
    apply sq_le_sq' _ hL
    have : 0 ≤ c / (N + g + 1) := by positivity
    linarith
  have h2 : (1 + V) ^ 2 ≤ K ^ 2 := by
    apply sq_le_sq' _ hV
    linarith
  have h3 : (c / (N + g + 1)) ^ 2 * d ≤ K ^ 2 := le_trans h1 (le_trans hupper h2)
  rw [div_pow] at h3
  have hM2 : (0 : ℝ) < (N + g + 1) ^ 2 := by positivity
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hM2] at h3
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hc2]
  nlinarith [h3]

/-- Retune inverse: a factor coprime to the modulus has a Bezout
inverse, so retuning can retain a prescribed coset. -/
theorem retune_inverse {D m : ℤ} (h : IsCoprime D m) :
    ∃ u v : ℤ, u * D + v * m = 1 := h

/-- The retuning factor `2^15 * 3^(217+g)` is coprime to any modulus
coprime to both `2` and `3`. -/
theorem retune_coprime {g m : ℕ} (h2 : Nat.Coprime 2 m)
    (h3 : Nat.Coprime 3 m) :
    Nat.Coprime (2 ^ 15 * 3 ^ (217 + g)) m := by
  exact Nat.coprime_mul_iff_left.mpr
    ⟨Nat.Coprime.pow_left 15 h2, Nat.Coprime.pow_left _ h3⟩

/-- Three pure ports, each bounded by `X`, combine to `3X`. -/
theorem three_ports {x y z X : ℝ}
    (hx : x ≤ X) (hy : y ≤ X) (hz : z ≤ X) :
    x + y + z ≤ 3 * X := by linarith

/-- The old tariff `2^g` is monotone in the grade. -/
theorem tariff_mono {g₁ g₂ : ℕ} (h : g₁ ≤ g₂) :
    (2 : ℝ) ^ g₁ ≤ 2 ^ g₂ :=
  pow_le_pow_right₀ (by norm_num) h

/-- Sanity check: the envelope bound at small values. -/
theorem example_envelope :
    (10 : ℝ) ≤ 2 * (2 ^ 2 + 1 + 1) := by norm_num

end CollatzConjecture.QuadraticWidthSurvivalCore
