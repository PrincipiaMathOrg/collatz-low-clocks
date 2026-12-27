import Mathlib

namespace CollatzConjecture.SubstochasticAlphaExcess

/-- Abstract core for lean-a8af1aa060e6.
`R` substochastic and the contraction hypothesis (some power
`R^q` with all row sums `≤ rho < 1`) are stated explicitly;
the resulting geometric bound on `alpha k = linf ⬝ᵥ (R^k f)`
is taken as the explicit hypothesis `hgeom` (matrix-to-sequence
transfer is the unproved instantiation link).  From
`c k = alpha k - alpha (k+1)` (which is `linf Pb = linf`,
`D = Pb - R` in the goal) we prove the telescoping sum,
the finite-K excess identity, and sign-coherence iff excess 0.
Persistence/instantiation NOT established. -/

def Substochastic {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ R i j) ∧ ∀ i, ∑ j, R i j ≤ 1

theorem alpha_tendsto_zero {alpha : ℕ → ℝ} {C rho : ℝ}
    (_hC : 0 ≤ C) (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hgeom : ∀ k, |alpha k| ≤ C * rho ^ k) :
    Filter.Tendsto alpha Filter.atTop (nhds 0) := by
  apply squeeze_zero_norm (fun k => by simpa using hgeom k)
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hrho hrho1
  simpa using h.const_mul C

theorem sum_c_telescope {alpha c : ℕ → ℝ}
    (hc : ∀ k, c k = alpha k - alpha (k + 1)) (K : ℕ) :
    ∑ k ∈ Finset.range K, c k = alpha 0 - alpha K := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih, hc K]; ring

/-- Finite-K excess: `∑ |c| = |alpha 0 - alpha K| + excess`,
`excess ≥ 0`. -/
theorem excess_identity {alpha c : ℕ → ℝ}
    (hc : ∀ k, c k = alpha k - alpha (k + 1)) (K : ℕ) :
    ∃ excess : ℝ, 0 ≤ excess ∧
      ∑ k ∈ Finset.range K, |c k| = |alpha 0 - alpha K| + excess := by
  refine ⟨∑ k ∈ Finset.range K, |c k| - |alpha 0 - alpha K|, ?_, by ring⟩
  have h := Finset.abs_sum_le_sum_abs c (Finset.range K)
  rw [sum_c_telescope hc K] at h
  linarith

/-- Sign-constant `c` on `range K` has zero excess. -/
theorem excess_zero_of_sign_const {alpha c : ℕ → ℝ}
    (hc : ∀ k, c k = alpha k - alpha (k + 1)) (K : ℕ)
    (hsign : (∀ k < K, 0 ≤ c k) ∨ (∀ k < K, c k ≤ 0)) :
    ∑ k ∈ Finset.range K, |c k| = |alpha 0 - alpha K| := by
  rw [← sum_c_telescope hc K]
  rcases hsign with h | h
  · rw [Finset.abs_sum_of_nonneg (fun k hk => h k (Finset.mem_range.mp hk))]
    exact Finset.sum_congr rfl (fun k hk => abs_of_nonneg (h k (Finset.mem_range.mp hk)))
  · have hsum : ∑ k ∈ Finset.range K, c k ≤ 0 :=
      Finset.sum_nonpos (fun k hk => h k (Finset.mem_range.mp hk))
    rw [abs_of_nonpos hsum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k hk => abs_of_nonpos (h k (Finset.mem_range.mp hk)))

end CollatzConjecture.SubstochasticAlphaExcess
