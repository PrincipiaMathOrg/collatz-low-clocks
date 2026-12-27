import Mathlib

/-! Paley--Zygmund positive-density core (delegate
lean-7bf93fcedda4).

Finite counting form: for nonnegative weights `X` on a finite set
`S` with mean `m`, the proportion of points with `X > θ * m`
cannot be too small when the second moment is controlled:
`(1 - θ)^2 * (∑ X)^2 ≤ |{X > θ * m}| * ∑ X^2`. In particular a
positive-density set of prefixes exists whenever the first moment
is comparable to the second.

Identifying the concrete joint-ancestor weights, the `(i)` and
`(ii')` moment inputs, and the StepOnS consumer with `X`, `S` and
the moment hypotheses is an explicit unproved input; the source
part states no definitions. Nothing here proves the sparse
reverse callbacks or Collatz. -/

namespace CollatzConjecture.PaleyZygmundDensity

open Finset

/-- Finite Paley--Zygmund: `(1-θ)^2 (∑ X)^2 ≤ |A| ∑ X^2` where
`A = {i ∈ S | θ * mean < X i}`, for nonnegative `X` and
`0 ≤ θ ≤ 1`. -/
theorem paley_zygmund {ι : Type*} (S : Finset ι) (X : ι → ℝ)
    (hX : ∀ i ∈ S, 0 ≤ X i) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∑ i ∈ S, X i) ^ 2
      ≤ ((S.filter (fun i => θ * ((∑ j ∈ S, X j) / S.card) < X i)).card : ℝ)
        * ∑ i ∈ S, (X i) ^ 2 := by
  classical
  set A := S.filter (fun i => θ * ((∑ j ∈ S, X j) / S.card) < X i)
    with hA
  set T := ∑ i ∈ S, X i with hT
  have hTnn : 0 ≤ T := Finset.sum_nonneg hX
  have hAsub : A ⊆ S := Finset.filter_subset _ _
  -- Split T into the part above θ * mean and the rest.
  have hsplit : T = (∑ i ∈ S \ A, X i) + ∑ i ∈ A, X i := by
    rw [hT, ← Finset.sum_sdiff hAsub]
  -- The rest is at most θ * T.
  have hrest : (∑ i ∈ S \ A, X i) ≤ θ * T := by
    by_cases hS : S.card = 0
    · have : S = ∅ := Finset.card_eq_zero.mp hS
      rw [this]
      simp only [Finset.empty_sdiff, Finset.sum_empty]
      exact mul_nonneg hθ hTnn
    · have hcard : (0 : ℝ) < S.card := by
        exact_mod_cast Nat.pos_of_ne_zero hS
      calc (∑ i ∈ S \ A, X i)
          ≤ ∑ _i ∈ S \ A, θ * (T / S.card) := by
            apply Finset.sum_le_sum
            intro i hi
            have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
            have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
            rw [hA, Finset.mem_filter] at hiA
            push_neg at hiA
            exact hiA hiS
        _ = ((S \ A).card : ℝ) * (θ * (T / S.card)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * (θ * (T / S.card)) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hθ (div_nonneg hTnn (by exact_mod_cast Nat.zero_le _)))
            exact_mod_cast Finset.card_le_card (Finset.sdiff_subset)
        _ = θ * T := by
            have hc : (S.card : ℝ) ≠ 0 := ne_of_gt hcard
            field_simp
  -- Hence (1-θ) T ≤ ∑_A X.
  have hU : (1 - θ) * T ≤ ∑ i ∈ A, X i := by linarith
  have hUnn : 0 ≤ ∑ i ∈ A, X i :=
    Finset.sum_nonneg (fun i hi => hX i (hAsub hi))
  -- Cauchy--Schwarz on A.
  have hCS : (∑ i ∈ A, X i) ^ 2
      ≤ (A.card : ℝ) * ∑ i ∈ A, (X i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) X
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  have hA2 : (∑ i ∈ A, (X i) ^ 2) ≤ ∑ i ∈ S, (X i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hAsub
      (fun i _ _ => sq_nonneg (X i))
  have hsq : ((1 - θ) * T) ^ 2 ≤ (∑ i ∈ A, X i) ^ 2 := by
    have hnn : 0 ≤ (1 - θ) * T :=
      mul_nonneg (by linarith) hTnn
    nlinarith [hU, hUnn, hnn,
      mul_nonneg (sub_nonneg.mpr hU) (add_nonneg hUnn hnn)]
  calc (1 - θ) ^ 2 * T ^ 2 = ((1 - θ) * T) ^ 2 := by ring
    _ ≤ (A.card : ℝ) * ∑ i ∈ A, (X i) ^ 2 := le_trans hsq hCS
    _ ≤ (A.card : ℝ) * ∑ i ∈ S, (X i) ^ 2 :=
        mul_le_mul_of_nonneg_left hA2 (by exact_mod_cast Nat.zero_le _)

/-- Positive-density corollary: if the second moment is at most
`K` times the squared first moment, the number of points above
`θ * mean` is at least `(1-θ)^2 / K`. -/
theorem card_lower_of_moments {ι : Type*} (S : Finset ι) (X : ι → ℝ)
    (hX : ∀ i ∈ S, 0 ≤ X i) {θ K : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hT : 0 < ∑ i ∈ S, X i) (hK : 0 < K)
    (h2 : (∑ i ∈ S, (X i) ^ 2) ≤ K * (∑ i ∈ S, X i) ^ 2) :
    (1 - θ) ^ 2 / K
      ≤ ((S.filter (fun i => θ * ((∑ j ∈ S, X j) / S.card) < X i)).card : ℝ) := by
  have h := paley_zygmund S X hX hθ hθ1
  have hcard : (0 : ℝ)
      ≤ ((S.filter (fun i => θ * ((∑ j ∈ S, X j) / S.card) < X i)).card : ℝ) := by
    positivity
  have hle : (1 - θ) ^ 2 * (∑ i ∈ S, X i) ^ 2
      ≤ ((S.filter (fun i => θ * ((∑ j ∈ S, X j) / S.card) < X i)).card : ℝ)
        * (K * (∑ i ∈ S, X i) ^ 2) :=
    le_trans h (mul_le_mul_of_nonneg_left h2 hcard)
  have hT2 : (0 : ℝ) < (∑ i ∈ S, X i) ^ 2 := by positivity
  rw [div_le_iff₀ hK]
  have := le_of_mul_le_mul_right (by
    calc (1 - θ) ^ 2 * (∑ i ∈ S, X i) ^ 2
        ≤ ((S.filter (fun i => θ * ((∑ j ∈ S, X j) / S.card) < X i)).card : ℝ)
          * (K * (∑ i ∈ S, X i) ^ 2) := hle
      _ = (((S.filter (fun i => θ * ((∑ j ∈ S, X j) / S.card) < X i)).card : ℝ)
          * K) * (∑ i ∈ S, X i) ^ 2 := by ring) hT2
  linarith

end CollatzConjecture.PaleyZygmundDensity
