import Mathlib

namespace CollatzConjecture.SScalingInvariance

/-! S-scaling invariance, gamma counterexamples, phi tau bound
(delegate lean-10cb7f0f0049; source thinking-f S-scalar/three-gamma note,
script audit/verify_thinking_f_s_scalar_gamma_ledger.py).

Abstract statements only. Purpose: pin that the magnitude of `S` is not a
share-persistence hypothesis (ratios/shares are scale-invariant, and a
fixed positive ratio is compatible with `S, G -> 0`), and record the phi
lower bound used on the tau/cond scalar-floor route. -/

/-- (a1) A ratio is invariant under common positive (indeed nonzero)
scaling of numerator and denominator. -/
theorem ratio_scaling {G S t : ℝ} (ht : t ≠ 0) :
    (t * G) / (t * S) = G / S :=
  mul_div_mul_left G S ht

/-- (a2) Shares over a finite weighted law are invariant under common
nonzero scaling of all weights: the share of `A` in the total mass does
not change when every weight is multiplied by `t ≠ 0`. -/
theorem share_scaling {ι : Type*} (s A : Finset ι) (w : ι → ℝ) {t : ℝ}
    (ht : t ≠ 0) :
    (∑ i ∈ A, t * w i) / (∑ i ∈ s, t * w i)
      = (∑ i ∈ A, w i) / (∑ i ∈ s, w i) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ ht

/-- (b1) Counterexample family: for any `S0 ≠ 0`, the sequences
`S n = S0 / 2^n` and `G n = (14/25) * S n` have constant ratio `14/25`
while both tend to `0`. A fixed positive ratio therefore does not imply
any positive floor on `S` (or `G`) itself. -/
theorem ratio_const_tendsto_zero {S0 : ℝ} (hS0 : S0 ≠ 0) :
    (∀ n : ℕ, ((14 / 25 : ℝ) * (S0 / 2 ^ n)) / (S0 / 2 ^ n) = 14 / 25)
      ∧ Filter.Tendsto (fun n : ℕ => S0 / 2 ^ n) Filter.atTop (nhds 0)
      ∧ Filter.Tendsto (fun n : ℕ => (14 / 25 : ℝ) * (S0 / 2 ^ n))
          Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hS : Filter.Tendsto (fun n : ℕ => S0 / 2 ^ n)
      Filter.atTop (nhds 0) := by
    have h := hpow.const_mul S0
    simp only [mul_zero] at h
    refine h.congr (fun n => ?_)
    rw [div_pow, one_pow]
    ring
  refine ⟨fun n => ?_, hS, ?_⟩
  · have hne : S0 / 2 ^ n ≠ 0 :=
      div_ne_zero hS0 (pow_ne_zero n (by norm_num))
    field_simp
  · have h := hS.const_mul (14 / 25 : ℝ)
    simpa using h

/-- (b2) A large `S` is also compatible with ratio `0`: `S = 9/10`,
`G = 0` has `G / S = 0`. Together with (b1), neither the size of `S` nor
a fixed ratio controls the other. -/
theorem ratio_zero_example : (0 : ℝ) / (9 / 10) = 0 := by norm_num

/-- (c) Phi tau bound: if `γ ∈ [0,1]`, `S_good ≥ a > 0`,
`0 ≤ S_bad ≤ 1`, and the denominator is positive, then the good share
`γ * S_good / (γ * S_good + (1 - γ) * S_bad)` is at least
`a * γ / (1 - (1 - a) * γ)`. Note `1 - (1 - a) * γ = a * γ + (1 - γ)`,
and cross-multiplying, the difference of the two sides' numerators is
`γ * (1 - γ) * (S_good - a * S_bad) ≥ 0`. -/
theorem phi_tau_bound {γ a S_good S_bad : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : 0 < a) (hgood : a ≤ S_good)
    (hbad0 : 0 ≤ S_bad) (hbad1 : S_bad ≤ 1)
    (hden : 0 < γ * S_good + (1 - γ) * S_bad) :
    a * γ / (1 - (1 - a) * γ)
      ≤ γ * S_good / (γ * S_good + (1 - γ) * S_bad) := by
  have hden2 : 0 < 1 - (1 - a) * γ := by
    have h1 : (1 - a) * γ ≤ 1 - a ∨ 1 ≤ a := by
      by_cases ha1 : a ≤ 1
      · left
        nlinarith [mul_le_mul_of_nonneg_left hγ1 (by linarith : (0:ℝ) ≤ 1 - a)]
      · right; linarith
    rcases h1 with h | h
    · linarith
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a - 1) hγ0]
  rw [div_le_div_iff₀ hden2 hden]
  have hkey : a * S_bad ≤ S_good := by
    calc a * S_bad ≤ a * 1 :=
          mul_le_mul_of_nonneg_left hbad1 (le_of_lt ha)
      _ = a := mul_one a
      _ ≤ S_good := hgood
  have hdiff : 0 ≤ γ * (1 - γ) * (S_good - a * S_bad) :=
    mul_nonneg (mul_nonneg hγ0 (by linarith)) (by linarith)
  nlinarith [hdiff]

#print axioms ratio_scaling
#print axioms share_scaling
#print axioms ratio_const_tendsto_zero
#print axioms ratio_zero_example
#print axioms phi_tau_bound

end CollatzConjecture.SScalingInvariance
