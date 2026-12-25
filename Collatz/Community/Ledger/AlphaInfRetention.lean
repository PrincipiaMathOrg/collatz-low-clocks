import Mathlib

/-!
# Alpha-inf retention: `sum |c_k| = |alpha_0 - alpha_inf| + excess`

Abstract finite/limit lemmas for the closed tie-break assembly
(thinking-g slices 50-55).  With `D = Pb - R`, `linf Pb = linf`,
`alpha_k = linf (R^k f)` and `c_k = linf (D R^k f)`, one has
`c_k = alpha_k - alpha_{k+1}`.  Hence the signed sum telescopes to
`alpha_0 - alpha_inf` when `alpha_k -> alpha_inf`, where `alpha_inf`
may be nonzero (retained mass on a closed reachable class); nothing
here assumes `alpha_inf = 0` or `R^k f -> 0`.

The absolute sum exceeds `|alpha_0 - alpha_inf|` by a nonnegative
excess, and equals it exactly when `c_k` is sign-constant.

Explicit hypotheses only: no census constants, persistence and
instantiation are not established.
-/

namespace AlphaInfRetention

open Finset Filter Topology Matrix

/-- The one-step identity `c_k = alpha_k - alpha_{k+1}` for
`c_k = linf ((Pb - R) (R^k f))`, `alpha_k = linf (R^k f)`,
given the stationarity hypothesis `linf Pb = linf` (vecMul form). -/
theorem c_eq_alpha_sub {n : ℕ} (Pb R : Matrix (Fin n) (Fin n) ℝ)
    (linf f : Fin n → ℝ) (hlinf : linf ᵥ* Pb = linf) (k : ℕ) :
    linf ⬝ᵥ ((Pb - R) *ᵥ (R ^ k *ᵥ f))
      = linf ⬝ᵥ (R ^ k *ᵥ f) - linf ⬝ᵥ (R ^ (k + 1) *ᵥ f) := by
  have hsub : (Pb - R) *ᵥ (R ^ k *ᵥ f)
      = Pb *ᵥ (R ^ k *ᵥ f) - R *ᵥ (R ^ k *ᵥ f) := by
    rw [Matrix.sub_mulVec]
  have hPb : linf ⬝ᵥ (Pb *ᵥ (R ^ k *ᵥ f)) = linf ⬝ᵥ (R ^ k *ᵥ f) := by
    rw [Matrix.dotProduct_mulVec, hlinf]
  have hR : R *ᵥ (R ^ k *ᵥ f) = R ^ (k + 1) *ᵥ f := by
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hdot : ∀ x y : Fin n → ℝ, linf ⬝ᵥ (x - y) = linf ⬝ᵥ x - linf ⬝ᵥ y := by
    intro x y
    simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [hsub, hdot, hPb, hR]

/-- Finite telescoping of the signed increments. -/
theorem sum_range_c (alpha : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range N, (alpha k - alpha (k + 1)) = alpha 0 - alpha N :=
  Finset.sum_range_sub' alpha N

/-- Finite excess decomposition: the absolute sum is
`|alpha_0 - alpha_N|` plus a nonnegative excess. -/
theorem exists_excess_finite (alpha : ℕ → ℝ) (N : ℕ) :
    ∃ excess : ℝ, 0 ≤ excess ∧
      ∑ k ∈ range N, |alpha k - alpha (k + 1)|
        = |alpha 0 - alpha N| + excess := by
  refine ⟨∑ k ∈ range N, |alpha k - alpha (k + 1)| - |alpha 0 - alpha N|,
    ?_, by ring⟩
  have h := Finset.abs_sum_le_sum_abs (fun k => alpha k - alpha (k + 1)) (range N)
  rw [sum_range_c] at h
  linarith

/-- Sign-constant increments: no excess in finite horizon. -/
theorem sum_abs_eq_of_sign_const_finite (alpha : ℕ → ℝ) (N : ℕ)
    (hsign : (∀ k < N, 0 ≤ alpha k - alpha (k + 1)) ∨
      (∀ k < N, alpha k - alpha (k + 1) ≤ 0)) :
    ∑ k ∈ range N, |alpha k - alpha (k + 1)| = |alpha 0 - alpha N| := by
  rcases hsign with hpos | hneg
  · have hsum : ∑ k ∈ range N, |alpha k - alpha (k + 1)|
        = ∑ k ∈ range N, (alpha k - alpha (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact abs_of_nonneg (hpos k (Finset.mem_range.mp hk))
    rw [hsum, sum_range_c]
    exact (abs_of_nonneg (by
      rw [← sum_range_c]
      exact Finset.sum_nonneg (fun k hk => hpos k (Finset.mem_range.mp hk)))).symm
  · have hsum : ∑ k ∈ range N, |alpha k - alpha (k + 1)|
        = ∑ k ∈ range N, -(alpha k - alpha (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact abs_of_nonpos (hneg k (Finset.mem_range.mp hk))
    rw [hsum, Finset.sum_neg_distrib, sum_range_c]
    exact (abs_of_nonpos (by
      rw [← sum_range_c]
      exact Finset.sum_nonpos (fun k hk => hneg k (Finset.mem_range.mp hk)))).symm

/-- Limit form: if `alpha_k -> alpha_inf` and the increments are
absolutely summable then the signed sum is `alpha_0 - alpha_inf`,
with `alpha_inf` arbitrary (possibly nonzero).  Absolute
summability is essential: partial sums alone give only conditional
convergence, for which `∑'` need not equal the telescoping limit. -/
theorem tsum_c_eq (alpha : ℕ → ℝ) {ainf : ℝ}
    (hlim : Tendsto alpha atTop (𝓝 ainf))
    (hsumm : Summable (fun k => |alpha k - alpha (k + 1)|)) :
    ∑' k, (alpha k - alpha (k + 1)) = alpha 0 - ainf := by
  have hpartial : Tendsto (fun N => ∑ k ∈ range N, (alpha k - alpha (k + 1)))
      atTop (𝓝 (alpha 0 - ainf)) := by
    simp only [sum_range_c]
    exact tendsto_const_nhds.sub hlim
  have hsigned : Summable (fun k => alpha k - alpha (k + 1)) :=
    Summable.of_abs hsumm
  exact tendsto_nhds_unique hsigned.hasSum.tendsto_sum_nat hpartial

/-- Limit excess decomposition under absolute summability. -/
theorem exists_excess_tsum (alpha : ℕ → ℝ) {ainf : ℝ}
    (hlim : Tendsto alpha atTop (𝓝 ainf))
    (hsumm : Summable (fun k => |alpha k - alpha (k + 1)|)) :
    ∃ excess : ℝ, 0 ≤ excess ∧
      ∑' k, |alpha k - alpha (k + 1)| = |alpha 0 - ainf| + excess := by
  refine ⟨∑' k, |alpha k - alpha (k + 1)| - |alpha 0 - ainf|, ?_, by ring⟩
  have hpartial_abs : Tendsto
      (fun N => ∑ k ∈ range N, |alpha k - alpha (k + 1)|)
      atTop (𝓝 (∑' k, |alpha k - alpha (k + 1)|)) :=
    hsumm.hasSum.tendsto_sum_nat
  have hpartial_bound : Tendsto (fun N => |alpha 0 - alpha N|)
      atTop (𝓝 |alpha 0 - ainf|) :=
    (tendsto_const_nhds.sub hlim).abs
  have hle : ∀ N, |alpha 0 - alpha N|
      ≤ ∑ k ∈ range N, |alpha k - alpha (k + 1)| := by
    intro N
    have h := Finset.abs_sum_le_sum_abs (fun k => alpha k - alpha (k + 1)) (range N)
    rwa [sum_range_c] at h
  have := le_of_tendsto_of_tendsto hpartial_bound hpartial_abs
    (Filter.Eventually.of_forall hle)
  linarith

/-- Sign-constant increments: no excess in the limit. -/
theorem tsum_abs_eq_of_sign_const (alpha : ℕ → ℝ) {ainf : ℝ}
    (hlim : Tendsto alpha atTop (𝓝 ainf))
    (hsumm : Summable (fun k => |alpha k - alpha (k + 1)|))
    (hsign : (∀ k, 0 ≤ alpha k - alpha (k + 1)) ∨
      (∀ k, alpha k - alpha (k + 1) ≤ 0)) :
    ∑' k, |alpha k - alpha (k + 1)| = |alpha 0 - ainf| := by
  have hpartial_abs : Tendsto
      (fun N => ∑ k ∈ range N, |alpha k - alpha (k + 1)|)
      atTop (𝓝 (∑' k, |alpha k - alpha (k + 1)|)) :=
    hsumm.hasSum.tendsto_sum_nat
  have hpartial_eq : ∀ N, ∑ k ∈ range N, |alpha k - alpha (k + 1)|
      = |alpha 0 - alpha N| := by
    intro N
    apply sum_abs_eq_of_sign_const_finite
    rcases hsign with h | h
    · exact Or.inl (fun k _ => h k)
    · exact Or.inr (fun k _ => h k)
  have hpartial_bound : Tendsto (fun N => |alpha 0 - alpha N|)
      atTop (𝓝 |alpha 0 - ainf|) :=
    (tendsto_const_nhds.sub hlim).abs
  exact tendsto_nhds_unique hpartial_abs
    (hpartial_bound.congr (fun N => (hpartial_eq N).symm))

/-- Closed-class retention bundle: with a closed reachable class `C`
(row sums of `R` equal `1` on `C`, `R` maps `C` into `C`, stated
exactly) and geometric-style convergence `alpha_k -> alpha_inf`
stated as a Tendsto hypothesis, the signed sum is
`alpha_0 - alpha_inf` and the absolute sum is
`|alpha_0 - alpha_inf| + excess`.  The class hypotheses are not
needed for these identities; in particular `alpha_inf` is not
assumed to be `0`. -/
theorem closed_class_retention {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n))
    (_hrow : ∀ i ∈ C, ∑ j, R i j = 1)
    (_hclosed : ∀ i ∈ C, ∀ j ∉ C, R i j = 0)
    (alpha : ℕ → ℝ) {ainf : ℝ}
    (hlim : Tendsto alpha atTop (𝓝 ainf))
    (hsumm : Summable (fun k => |alpha k - alpha (k + 1)|)) :
    ∑' k, (alpha k - alpha (k + 1)) = alpha 0 - ainf ∧
    ∃ excess : ℝ, 0 ≤ excess ∧
      ∑' k, |alpha k - alpha (k + 1)| = |alpha 0 - ainf| + excess :=
  ⟨tsum_c_eq alpha hlim hsumm, exists_excess_tsum alpha hlim hsumm⟩

/-- `alpha_inf` can be nonzero: constant `alpha = 1` has zero
increments and retained limit `1 ≠ 0`. -/
theorem alpha_inf_nonzero_example :
    Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) ∧
    ∑' k, ((fun _ : ℕ => (1 : ℝ)) k - (fun _ : ℕ => (1 : ℝ)) (k + 1)) = 0 ∧
    (1 : ℝ) ≠ 0 := by
  refine ⟨tendsto_const_nhds, ?_, one_ne_zero⟩
  simp

end AlphaInfRetention

#print axioms AlphaInfRetention.c_eq_alpha_sub
#print axioms AlphaInfRetention.exists_excess_tsum
#print axioms AlphaInfRetention.tsum_abs_eq_of_sign_const
