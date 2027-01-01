import Mathlib

/-!
[lean-h] lean-4702aaf8ce28: chunk-domination invariance and the
dominated-law CVaR bound (abstract finite version, 50b0 consumer).
No census numbers, no Collatz dynamics. The bound E_mu f <= CVaR_p
is stated against every threshold t (the inf_t form); sharpness /
attainment by a split threshold atom is a separate remainder.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.ChunkDominationCVaR

open Finset

/-- Algebra core of domination invariance: if `pb * a ≤ c` then the
normalized `a / A` is at most the normalized `c / C` divided by the
updated share `pb * A / C`. -/
theorem normalized_le_of_mul_le {a A c C pb : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hpb : 0 < pb) (h : pb * a ≤ c) :
    a / A ≤ (c / C) / (pb * A / C) := by
  have h1 : (c / C) / (pb * A / C) = c / (pb * A) := by
    field_simp
  rw [h1, div_le_iff₀ hA, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : (0:ℝ) < pb * A)]
  calc a * (pb * A) = (pb * a) * A := by ring
    _ ≤ c * A := mul_le_mul_of_nonneg_right h hA.le

/-- (1) Chunk-domination invariance under a nonnegative linear map.
`mu b` is the law of chunk `b`, `p b` its share, `nu = ∑ b, p b • mu b`
the pooled law, `T` a nonnegative matrix (cell projection folded in).
Pointwise, normalized `T (mu b)` is at most normalized `T nu` divided
by the updated share `p b * |T (mu b)| / |T nu|`. -/
theorem chunk_domination_invariant {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : κ → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j)
    (mu : ι → ι → ℝ) (hmu : ∀ b j, 0 ≤ mu b j)
    (p : ι → ℝ) (hp : ∀ b, 0 ≤ p b)
    (b : ι) (hb : 0 < p b) (i : κ)
    (hmass : 0 < ∑ i', ∑ j, T i' j * mu b j)
    (hmassNu : 0 < ∑ i', ∑ j, T i' j * (∑ b', p b' * mu b' j)) :
    (∑ j, T i j * mu b j) / (∑ i', ∑ j, T i' j * mu b j) ≤
      ((∑ j, T i j * (∑ b', p b' * mu b' j)) /
        (∑ i', ∑ j, T i' j * (∑ b', p b' * mu b' j))) /
        (p b * (∑ i', ∑ j, T i' j * mu b j) /
          (∑ i', ∑ j, T i' j * (∑ b', p b' * mu b' j))) := by
  apply normalized_le_of_mul_le hmass hmassNu hb
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  have hterm : p b * (T i j * mu b j) ≤
      ∑ b', T i j * (p b' * mu b' j) := by
    have hsingle : T i j * (p b * mu b j) ≤
        ∑ b', T i j * (p b' * mu b' j) :=
      Finset.single_le_sum
        (fun b' _ => mul_nonneg (hT i j)
          (mul_nonneg (hp b') (hmu b' j))) (Finset.mem_univ b)
    calc p b * (T i j * mu b j) = T i j * (p b * mu b j) := by ring
      _ ≤ ∑ b', T i j * (p b' * mu b' j) := hsingle
  exact hterm

/-- (2a) CVaR bound, inf_t form: if `mu ≤ nu / p` pointwise and both
are probability laws, then `E_mu f ≤ t + E_nu (f - t)_+ / p` for
every threshold `t`, hence `E_mu f ≤ inf_t (t + E_nu (f-t)_+ / p)`. -/
theorem expectation_le_cvar_threshold {ι : Type*} [Fintype ι]
    (mu nu f : ι → ℝ) (p t : ℝ) (hp : 0 < p)
    (hmu : ∑ i, mu i = 1) (hmunn : ∀ i, 0 ≤ mu i) (hnu : ∀ i, 0 ≤ nu i)
    (hdom : ∀ i, mu i ≤ nu i / p) :
    ∑ i, mu i * f i ≤ t + (∑ i, nu i * max (f i - t) 0) / p := by
  have h1 : ∑ i, mu i * f i ≤ ∑ i, mu i * (t + max (f i - t) 0) := by
    apply Finset.sum_le_sum
    intro i _
    have hfi : f i ≤ t + max (f i - t) 0 := by
      have := le_max_left (f i - t) 0
      linarith
    exact mul_le_mul_of_nonneg_left hfi (hmunn i)
  have h2 : ∑ i, mu i * (t + max (f i - t) 0) =
      t + ∑ i, mu i * max (f i - t) 0 := by
    rw [show (∑ i, mu i * (t + max (f i - t) 0)) =
        ∑ i, (mu i * t + mu i * max (f i - t) 0) from
      Finset.sum_congr rfl fun i _ => mul_add _ _ _]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmu, one_mul]
  have h3 : ∑ i, mu i * max (f i - t) 0 ≤
      (∑ i, nu i * max (f i - t) 0) / p := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have hmax : 0 ≤ max (f i - t) 0 := le_max_right _ _
    calc mu i * max (f i - t) 0 ≤ (nu i / p) * max (f i - t) 0 :=
          mul_le_mul_of_nonneg_right (hdom i) hmax
      _ = nu i * max (f i - t) 0 / p := by ring
  rw [h2] at h1
  linarith [h1, h3]

/-- (2b) Total variation bound: a probability law dominated by
`nu / p` pointwise is within `1 - p` of `nu` in total variation
(half the L1 distance). -/
theorem tv_le_one_sub {ι : Type*} [Fintype ι]
    (mu nu : ι → ℝ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hmu : ∑ i, mu i = 1) (hnu : ∑ i, nu i = 1)
    (hmunn : ∀ i, 0 ≤ mu i) (hnunn : ∀ i, 0 ≤ nu i)
    (hdom : ∀ i, mu i ≤ nu i / p) :
    (∑ i, |mu i - nu i|) / 2 ≤ 1 - p := by
  classical
  set A : Finset ι := Finset.univ.filter (fun i => nu i < mu i) with hA
  have hpos : ∑ i, |mu i - nu i| = 2 * ∑ i ∈ A, (mu i - nu i) := by
    have hsplit : ∑ i, |mu i - nu i| =
        ∑ i ∈ A, (mu i - nu i) + ∑ i ∈ Aᶜ, (nu i - mu i) := by
      rw [← Finset.sum_add_sum_compl A (fun i => |mu i - nu i|)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [abs_of_pos (by linarith : 0 < mu i - nu i)]
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, not_lt] at hi
        rw [abs_of_nonpos (by linarith : mu i - nu i ≤ 0)]
        ring
    have hsum : ∑ i ∈ A, (mu i - nu i) = ∑ i ∈ Aᶜ, (nu i - mu i) := by
      have h1 : ∑ i ∈ A, (mu i - nu i) + ∑ i ∈ Aᶜ, (mu i - nu i) = 0 := by
        rw [Finset.sum_add_sum_compl]
        simp [Finset.sum_sub_distrib, hmu, hnu]
      have h2 : ∑ i ∈ Aᶜ, (nu i - mu i) = -∑ i ∈ Aᶜ, (mu i - nu i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      linarith
    linarith [hsplit, hsum]
  have hA_mu : ∑ i ∈ A, mu i ≤ 1 := by
    calc ∑ i ∈ A, mu i ≤ ∑ i, mu i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun i _ _ => hmunn i)
      _ = 1 := hmu
  have hA_dom : p * ∑ i ∈ A, mu i ≤ ∑ i ∈ A, nu i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := hdom i
    rw [le_div_iff₀ hp] at h
    linarith [h]
  have htv : ∑ i ∈ A, (mu i - nu i) ≤ 1 - p := by
    rw [Finset.sum_sub_distrib]
    have hSmunn : 0 ≤ ∑ i ∈ A, mu i :=
      Finset.sum_nonneg (fun i _ => hmunn i)
    calc ∑ i ∈ A, mu i - ∑ i ∈ A, nu i
        ≤ ∑ i ∈ A, mu i - p * ∑ i ∈ A, mu i := by linarith [hA_dom]
      _ = (1 - p) * ∑ i ∈ A, mu i := by ring
      _ ≤ (1 - p) * 1 :=
          mul_le_mul_of_nonneg_left hA_mu (by linarith : (0:ℝ) ≤ 1 - p)
      _ = 1 - p := mul_one _
  rw [hpos]
  linarith [htv]

end CollatzConjecture.ChunkDominationCVaR
