import Mathlib

/-!
# Two-sided Collatz–Wielandt bounds and the `λ_L` rate from increment decay

Part `lean-cf9d91eeb675` (source n-144cd23c99 §2, n-a2ae299392 "What remains").

Setting: a finite index type `S`, a matrix `A : S → S → ℝ` with nonnegative entries, a
positive test vector `v`, and its image `w = A v`.

* `norm_eigenvalue_le` (upper Collatz–Wielandt): if `w ≤ R • v` pointwise, every complex
  eigenvalue `μ` of `A` has `‖μ‖ ≤ R`.
* `le_eigenvalue_of_left` (lower Collatz–Wielandt): if `r • v ≤ w` pointwise, every real `μ`
  with a nonnegative, nonzero left eigenvector has `r ≤ μ`. (For the Perron root of a
  stochastic-type operator this left eigenvector is the stationary measure.)
* `norm_eigenvalue_le_one_add`, `one_sub_le_eigenvalue`: the increment form. With
  `|w i - v i| ≤ D` and `m ≤ v i`, `0 < m`: `‖μ‖ ≤ 1 + D/m` and `1 - D/m ≤ μ`.
* `eigenvalue_rate`: the n-144cd23c99 consumer: if `D ≤ C ρ^(L-1)` and `c ≤ m`, `0 < c`, then
  `‖μ‖ ≤ 1 + (C/c) ρ^(L-1)` (and the matching lower bound `eigenvalue_rate_lower`).
* `norm_eigenvalue_le_one_add_sharp`: the constant is attained (`A = (1 + D/m) • 1`,
  `v = m`).

In n-144cd23c99 the instance is `A = T_L`, `v = V_{L-1} > 0`, `w = T_L V_{L-1} = V_L`
(thirds-periodicity collapses the branches), `D = D_{L-1} = ‖V_L - V_{L-1}‖_∞`,
`m = min V_{L-1}`. The open inputs `D_k ≤ C ρ^k` and `min_k V_k ≥ c > 0` stay hypotheses.
-/

namespace CollatzWielandtTwoSided

open Finset

variable {S : Type*} [Fintype S]

/-- **Upper Collatz–Wielandt bound.** Nonnegative `A`, positive `v`, `A v ≤ R v`:
every eigenvalue has modulus at most `R`. -/
theorem norm_eigenvalue_le (A : S → S → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (v : S → ℝ) (hv : ∀ i, 0 < v i) (R : ℝ)
    (hR : ∀ i, ∑ j, A i j * v j ≤ R * v i)
    (μ : ℂ) (x : S → ℂ) (hx : x ≠ 0)
    (heig : ∀ i, ∑ j, (A i j : ℂ) * x j = μ * x i) :
    ‖μ‖ ≤ R := by
  classical
  have hne : (univ : Finset S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    exact hx (funext fun i => (h.false i).elim)
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image univ (fun i => ‖x i‖ / v i) hne
  set t := ‖x i0‖ / v i0 with ht
  have hxle : ∀ j, ‖x j‖ ≤ t * v j := by
    intro j
    have := hmax j (mem_univ j)
    rw [div_le_iff₀ (hv j)] at this
    exact this
  have htpos : 0 < t := by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have h1 : 0 < ‖x j‖ := norm_pos_iff.mpr hj
    have h2 := hxle j
    by_contra h3
    push Not at h3
    nlinarith [hv j]
  have hxi0 : ‖x i0‖ = t * v i0 := by
    rw [ht, div_mul_cancel₀ _ (hv i0).ne']
  have key : ‖μ‖ * (t * v i0) ≤ R * (t * v i0) := by
    calc ‖μ‖ * (t * v i0) = ‖μ * x i0‖ := by rw [norm_mul, hxi0]
      _ = ‖∑ j, (A i0 j : ℂ) * x j‖ := by rw [heig i0]
      _ ≤ ∑ j, ‖(A i0 j : ℂ) * x j‖ := norm_sum_le _ _
      _ = ∑ j, A i0 j * ‖x j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i0 j)]
      _ ≤ ∑ j, A i0 j * (t * v j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxle j) (hA i0 j)
      _ = t * ∑ j, A i0 j * v j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ t * (R * v i0) := mul_le_mul_of_nonneg_left (hR i0) htpos.le
      _ = R * (t * v i0) := by ring
  exact le_of_mul_le_mul_right key (mul_pos htpos (hv i0))

/-- **Lower Collatz–Wielandt bound.** Nonnegative `A`, positive `v`, `r v ≤ A v`: every real
`μ` with a nonnegative nonzero left eigenvector `y` (`y A = μ y`) satisfies `r ≤ μ`. -/
theorem le_eigenvalue_of_left (A : S → S → ℝ)
    (v : S → ℝ) (hv : ∀ i, 0 < v i) (r : ℝ)
    (hr : ∀ i, r * v i ≤ ∑ j, A i j * v j)
    (μ : ℝ) (y : S → ℝ) (hy : ∀ i, 0 ≤ y i) (hy0 : y ≠ 0)
    (hleft : ∀ j, ∑ i, y i * A i j = μ * y j) :
    r ≤ μ := by
  classical
  set Y := ∑ i, y i * v i with hY
  have hYpos : 0 < Y := by
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra h; push Not at h; exact hy0 (funext h)
    have hk' : 0 < y k * v k := mul_pos (lt_of_le_of_ne (hy k) (Ne.symm hk)) (hv k)
    calc 0 < y k * v k := hk'
      _ ≤ Y := Finset.single_le_sum (f := fun i => y i * v i)
          (fun i _ => mul_nonneg (hy i) (hv i).le) (mem_univ k)
  have hswap : ∑ i, y i * ∑ j, A i j * v j = μ * Y := by
    calc ∑ i, y i * ∑ j, A i j * v j = ∑ i, ∑ j, y i * A i j * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, y i * A i j * v j := Finset.sum_comm
      _ = ∑ j, (∑ i, y i * A i j) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ j, μ * y j * v j := by
          refine Finset.sum_congr rfl fun j _ => by rw [hleft j]
      _ = μ * Y := by
          rw [hY, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hlow : r * Y ≤ μ * Y := by
    rw [← hswap, hY, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_left (hr i) (hy i)
      linarith
  exact le_of_mul_le_mul_right hlow hYpos

/-- Pointwise: `|w - v| ≤ D`, `m ≤ v`, `0 < m` give `w ≤ (1 + D/m) v`. -/
theorem le_one_add_mul {vi wi D m : ℝ} (hm : 0 < m) (hmv : m ≤ vi)
    (hD : |wi - vi| ≤ D) : wi ≤ (1 + D / m) * vi := by
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) hD
  have h1 : wi - vi ≤ D := le_trans (le_abs_self _) hD
  have h2 : D ≤ D / m * vi := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left hmv hD0
  nlinarith

/-- Pointwise: `|w - v| ≤ D`, `m ≤ v`, `0 < m` give `(1 - D/m) v ≤ w`. -/
theorem one_sub_mul_le {vi wi D m : ℝ} (hm : 0 < m) (hmv : m ≤ vi)
    (hD : |wi - vi| ≤ D) : (1 - D / m) * vi ≤ wi := by
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) hD
  have h1 : -D ≤ wi - vi := by
    have := neg_abs_le (wi - vi); linarith
  have h2 : D ≤ D / m * vi := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left hmv hD0
  nlinarith

/-- **Increment form, upper.** `|A v - v| ≤ D`, `min v ≥ m > 0` ⇒ `‖μ‖ ≤ 1 + D/m`. -/
theorem norm_eigenvalue_le_one_add (A : S → S → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (v : S → ℝ) (D m : ℝ) (hm : 0 < m) (hmv : ∀ i, m ≤ v i)
    (hD : ∀ i, |∑ j, A i j * v j - v i| ≤ D)
    (μ : ℂ) (x : S → ℂ) (hx : x ≠ 0)
    (heig : ∀ i, ∑ j, (A i j : ℂ) * x j = μ * x i) :
    ‖μ‖ ≤ 1 + D / m :=
  norm_eigenvalue_le A hA v (fun i => lt_of_lt_of_le hm (hmv i)) (1 + D / m)
    (fun i => le_one_add_mul hm (hmv i) (hD i)) μ x hx heig

/-- **Increment form, lower.** Same hypotheses plus a nonnegative left eigenvector:
`1 - D/m ≤ μ`. -/
theorem one_sub_le_eigenvalue (A : S → S → ℝ)
    (v : S → ℝ) (D m : ℝ) (hm : 0 < m) (hmv : ∀ i, m ≤ v i)
    (hD : ∀ i, |∑ j, A i j * v j - v i| ≤ D)
    (μ : ℝ) (y : S → ℝ) (hy : ∀ i, 0 ≤ y i) (hy0 : y ≠ 0)
    (hleft : ∀ j, ∑ i, y i * A i j = μ * y j) :
    1 - D / m ≤ μ :=
  le_eigenvalue_of_left A v (fun i => lt_of_lt_of_le hm (hmv i)) (1 - D / m)
    (fun i => one_sub_mul_le hm (hmv i) (hD i)) μ y hy hy0 hleft

/-- `D ≤ C ρ^n`, `c ≤ m`, `0 < c` give `D/m ≤ (C/c) ρ^n` (any real `ρ`). -/
theorem div_le_rate {D m C c ρ : ℝ} (n : ℕ) (hc : 0 < c) (hcm : c ≤ m)
    (hD0 : 0 ≤ D) (hDle : D ≤ C * ρ ^ n) : D / m ≤ C / c * ρ ^ n := by
  have hm : 0 < m := lt_of_lt_of_le hc hcm
  have hC : 0 ≤ C * ρ ^ n := le_trans hD0 hDle
  calc D / m ≤ C * ρ ^ n / m := div_le_div_of_nonneg_right hDle hm.le
    _ ≤ C * ρ ^ n / c := div_le_div_of_nonneg_left hC hc hcm
    _ = C / c * ρ ^ n := by ring

/-- **The n-144cd23c99 rate (upper).** Increment decay `D_{L-1} ≤ C ρ^(L-1)` and a uniform
floor `min V_{L-1} ≥ c > 0` give `‖μ‖ ≤ 1 + (C/c) ρ^(L-1)` for every eigenvalue. -/
theorem eigenvalue_rate (A : S → S → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (v : S → ℝ) (D m C c ρ : ℝ) (L : ℕ) (hc : 0 < c) (hcm : c ≤ m)
    (hmv : ∀ i, m ≤ v i) (hD : ∀ i, |∑ j, A i j * v j - v i| ≤ D)
    (hDle : D ≤ C * ρ ^ (L - 1))
    (μ : ℂ) (x : S → ℂ) (hx : x ≠ 0)
    (heig : ∀ i, ∑ j, (A i j : ℂ) * x j = μ * x i) :
    ‖μ‖ ≤ 1 + C / c * ρ ^ (L - 1) := by
  have hm : 0 < m := lt_of_lt_of_le hc hcm
  have hne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hx (funext fun i => (IsEmpty.false i).elim)
  obtain ⟨i⟩ := hne
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD i)
  have h1 := norm_eigenvalue_le_one_add A hA v D m hm hmv hD μ x hx heig
  have h2 := div_le_rate (L - 1) hc hcm hD0 hDle
  linarith

/-- **The n-144cd23c99 rate (lower).** With a nonnegative left eigenvector (the Perron root):
`1 - (C/c) ρ^(L-1) ≤ μ`. Together with `eigenvalue_rate`, `|μ - 1| ≤ (C/c) ρ^(L-1)`. -/
theorem eigenvalue_rate_lower (A : S → S → ℝ)
    (v : S → ℝ) (D m C c ρ : ℝ) (L : ℕ) (hc : 0 < c) (hcm : c ≤ m)
    (hmv : ∀ i, m ≤ v i) (hD : ∀ i, |∑ j, A i j * v j - v i| ≤ D)
    (hDle : D ≤ C * ρ ^ (L - 1))
    (μ : ℝ) (y : S → ℝ) (hy : ∀ i, 0 ≤ y i) (hy0 : y ≠ 0)
    (hleft : ∀ j, ∑ i, y i * A i j = μ * y j) :
    1 - C / c * ρ ^ (L - 1) ≤ μ := by
  have hm : 0 < m := lt_of_lt_of_le hc hcm
  obtain ⟨k, -⟩ : ∃ k, y k ≠ 0 := by
    by_contra h; push Not at h; exact hy0 (funext h)
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD k)
  have h1 := one_sub_le_eigenvalue A v D m hm hmv hD μ y hy hy0 hleft
  have h2 := div_le_rate (L - 1) hc hcm hD0 hDle
  linarith

/-- **Sharpness.** For every `D ≥ 0`, `m > 0` the bound `1 + D/m` is attained: the scalar
matrix `(1 + D/m) • 1` on any nonempty `S`, test vector `v ≡ m`, eigenvalue `1 + D/m`. -/
theorem norm_eigenvalue_le_one_add_sharp [DecidableEq S] [Nonempty S] (D m : ℝ)
    (hD : 0 ≤ D) (hm : 0 < m) :
    let A : S → S → ℝ := fun i j => if i = j then 1 + D / m else 0
    (∀ i, |∑ j, A i j * m - m| ≤ D) ∧
      (∀ i, ∑ j, ((A i j : ℝ) : ℂ) * (1 : ℂ) = ((1 + D / m : ℝ) : ℂ) * 1) ∧
      ‖((1 + D / m : ℝ) : ℂ)‖ = 1 + D / m := by
  intro A
  have hpos : 0 ≤ 1 + D / m := by positivity
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · simp only [A, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [show (1 + D / m) * m - m = D by field_simp; ring, abs_of_nonneg hD]
  · simp only [A, mul_one]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg hpos]

end CollatzWielandtTwoSided
