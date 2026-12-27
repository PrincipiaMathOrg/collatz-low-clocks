import Mathlib

/-!
# Interpolation lemma and the `ℓ¹` mass of the `|cos πx|` Fourier ratios (n-5bd0d09f3d)

* `interpolation`: for `φ(m) = ∏_{j<t} |cos(π m δ_j)|` and `K ≥ 1`,
  `mean_{1≤m≤K} φ(m)² ≤ (max_{1≤m≤K} φ(m)) · mean_{1≤m≤K} φ(m)` (`α = 1/2`), from the
  pointwise bound `f² ≤ M f` for `0 ≤ f ≤ M` (`sum_sq_le`).
* `sum_abs_ratio`: with `a_k/a_0 = (-1)^{k+1}/(4k²-1)` (`ratio`),
  `∑_{k ∈ ℤ} |a_k/a_0| = 2`, via the telescoping `∑_{n≥0} 1/((2n+1)(2n+3)) = 1/2`.
The Fourier integrals `a_0 = 2/π`, `a_{±k} = (2/π)(-1)^{k+1}/(4k²-1)` themselves are not
formalized here.
-/

namespace CollatzConjecture.CosInterpolation

open Finset Real Filter Topology

/-- `φ(m) = ∏_{j<t} |cos(π m δ_j)|`. -/
noncomputable def phi (t : ℕ) (δ : ℕ → ℝ) (m : ℕ) : ℝ := ∏ j ∈ range t, |cos (π * m * δ j)|

theorem phi_nonneg (t : ℕ) (δ : ℕ → ℝ) (m : ℕ) : 0 ≤ phi t δ m :=
  prod_nonneg (fun _ _ => abs_nonneg _)

theorem sum_sq_le (s : Finset ℕ) (f : ℕ → ℝ) (M : ℝ) (h0 : ∀ m ∈ s, 0 ≤ f m)
    (hM : ∀ m ∈ s, f m ≤ M) : ∑ m ∈ s, f m ^ 2 ≤ M * ∑ m ∈ s, f m := by
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hM m hm) (h0 m hm)

theorem interpolation (t K : ℕ) (δ : ℕ → ℝ) (hK : 1 ≤ K) :
    (∑ m ∈ Icc 1 K, phi t δ m ^ 2) / K ≤
      (Icc 1 K).sup' (nonempty_Icc.mpr hK) (phi t δ) * ((∑ m ∈ Icc 1 K, phi t δ m) / K) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_sq_le _ _ _ (fun m _ => phi_nonneg t δ m) (fun m hm => le_sup' (phi t δ) hm)

theorem partial_sum (n : ℕ) :
    ∑ i ∈ range n, (1 : ℝ) / ((2 * i + 1) * (2 * i + 3)) = (1 - 1 / (2 * n + 1)) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    have h5 : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
    field_simp
    ring

theorem hasSum_tele : HasSum (fun i : ℕ => (1 : ℝ) / ((2 * i + 1) * (2 * i + 3))) (1 / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  simp_rw [partial_sum]
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * n + 1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
    · intro n; positivity
    · intro n
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  have h2 := (h1.const_sub 1).div_const 2
  have e : ((1 : ℝ) - 0) / 2 = 1 / 2 := by norm_num
  rw [e] at h2
  exact h2

/-- `a_k / a_0 = (-1)^{k+1} / (4k² - 1)` for the Fourier coefficients of `|cos πx|`. -/
noncomputable def ratio (k : ℤ) : ℝ := (-1) ^ (k.natAbs + 1) / (4 * (k : ℝ) ^ 2 - 1)

theorem abs_ratio (k : ℤ) (n : ℕ) (hk : k.natAbs = n + 1) :
    |ratio k| = 1 / ((2 * n + 1) * (2 * n + 3)) := by
  have hz := Int.natAbs_sq k
  rw [hk] at hz
  have hsq : (k : ℝ) ^ 2 = ((n : ℝ) + 1) ^ 2 := by
    have : (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 = (k : ℝ) ^ 2 := by exact_mod_cast hz
    rw [← this]
    push_cast
    ring
  have hpos : (0 : ℝ) < 4 * ((n : ℝ) + 1) ^ 2 - 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  unfold ratio
  rw [hk, hsq, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpos]
  congr 1
  ring

theorem abs_ratio_zero : |ratio 0| = 1 := by
  unfold ratio
  simp

theorem sum_abs_ratio : HasSum (fun k : ℤ => |ratio k|) 2 := by
  have h0 : |ratio 0| = 1 := abs_ratio_zero
  have hf : (fun n : ℕ => |ratio ((n + 1 : ℕ) : ℤ)|) =
      fun i : ℕ => (1 : ℝ) / ((2 * i + 1) * (2 * i + 3)) :=
    funext fun n => abs_ratio _ n rfl
  have hg : (fun n : ℕ => |ratio (-((n : ℤ) + 1))|) =
      fun i : ℕ => (1 : ℝ) / ((2 * i + 1) * (2 * i + 3)) :=
    funext fun n => abs_ratio _ n (by rw [Int.natAbs_neg]; first | rfl | omega | simp)
  have h1 : HasSum (fun n : ℕ => |ratio ((n + 1 : ℕ) : ℤ)|)
      (3 / 2 - ∑ i ∈ range 1, |ratio (i : ℤ)|) := by
    rw [sum_range_one, Nat.cast_zero, h0, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, hf]
    exact hasSum_tele
  have hpos : HasSum (fun n : ℕ => |ratio (n : ℤ)|) (3 / 2) :=
    (hasSum_nat_add_iff' (f := fun n : ℕ => |ratio (n : ℤ)|) 1).mp h1
  have hneg : HasSum (fun n : ℕ => |ratio (-((n : ℤ) + 1))|) (1 / 2) := by
    rw [hg]
    exact hasSum_tele
  have := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => |ratio k|) hpos hneg
  rw [show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num] at this
  exact this

end CollatzConjecture.CosInterpolation
