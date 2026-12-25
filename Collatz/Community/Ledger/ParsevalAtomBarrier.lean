import Mathlib.Tactic

namespace CollatzConjecture.ParsevalAtomBarrier

/- Staged abstract core: rotation-orbit dichotomy packaging,
Parseval atom barrier (finite Cauchy--Schwarz), determinant
codim-height consequence, conditional tradeoff algebra.
Fourier/rotation identification, determinant hypothesis (*),
CountSaving, and any theta > 0 existence are explicit
hypotheses / not claimed. -/

/-- Primitive-word dichotomy consequence: a count that is
either 0 or at least k, if below k, is 0. -/
theorem count_eq_zero_of_lt {N k : ℕ} (h : N = 0 ∨ k ≤ N)
    (hlt : N < k) : N = 0 := by
  rcases h with h | h
  · exact h
  · omega

/-- Parseval atom barrier, finite form: for rationals indexed
by a finset of card W > 0, the sum of squares is at least
(sum)^2 / W. No atom can hide below the average energy. -/
theorem sum_sq_ge {ι : Type*} (s : Finset ι) (a : ι → ℚ)
    (hW : 0 < s.card) :
    (∑ i ∈ s, a i) ^ 2 / s.card ≤ ∑ i ∈ s, a i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a (fun _ => (1 : ℚ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hcs
  rw [div_le_iff₀ (by exact_mod_cast hW)]
  exact hcs

/-- Atom barrier in M/W form: if the squared total mass is
at least M, total energy is at least M / W. -/
theorem energy_ge_div {ι : Type*} (s : Finset ι) (a : ι → ℚ)
    (hW : 0 < s.card) {M : ℚ} (hM : M ≤ (∑ i ∈ s, a i) ^ 2) :
    M / s.card ≤ ∑ i ∈ s, a i ^ 2 := by
  refine le_trans ?_ (sum_sq_ge s a hW)
  gcongr

/-- Spectral cap packaging: 2 * gamma ≤ H gives gamma ≤ H/2. -/
theorem gamma_le_half {gamma H : ℚ} (h : 2 * gamma ≤ H) :
    gamma ≤ H / 2 := by linarith

/-- Determinant codim-height consequence: if hypothesis (*)
excludes d ≤ N, then N < d. The determinant input itself is
the explicit hypothesis. -/
theorem count_lt_of_det {N d : ℕ} (hdet : ¬ d ≤ N) : N < d :=
  Nat.lt_of_not_ge hdet

/-- Combined: determinant bound plus primitive dichotomy
forces N = 0 when d ≤ k. -/
theorem count_eq_zero_of_det {N d k : ℕ}
    (h : N = 0 ∨ k ≤ N) (hdet : ¬ d ≤ N) (hdk : d ≤ k) :
    N = 0 :=
  count_eq_zero_of_lt h (lt_of_lt_of_le (count_lt_of_det hdet) hdk)

/-- Conditional tradeoff algebra: c < delta - C1*alpha/theta
with theta > 0 (hypothesis, not claimed to exist) clears to
c*theta < delta*theta - C1*alpha. -/
theorem tradeoff_clear {c delta C1 alpha theta : ℚ}
    (htheta : 0 < theta)
    (h : c < delta - C1 * alpha / theta) :
    c * theta < delta * theta - C1 * alpha := by
  have := mul_lt_mul_of_pos_right h htheta
  rwa [sub_mul, div_mul_cancel₀ _ (ne_of_gt htheta)] at this

/-- Saving lower-bound packaging: logD' ≥ c*k - E with
E ≤ C*k gives logD' ≥ (c - C)*k for k ≥ 0. CountSaving is
the explicit hypothesis supplying the first bound. -/
theorem saving_lower {logD c C E k : ℚ} (hk : 0 ≤ k)
    (h1 : c * k - E ≤ logD) (h2 : E ≤ C * k) :
    (c - C) * k ≤ logD := by
  nlinarith [h1, h2]

end CollatzConjecture.ParsevalAtomBarrier
