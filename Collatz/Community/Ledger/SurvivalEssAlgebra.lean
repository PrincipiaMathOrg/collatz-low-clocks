import Mathlib

/-!
# Survival bracket + phase-averaging ESS algebra (abstract core)

Part `lean-fad91b03de28`, auditing notes `n-b59d9c9f90`, `n-24e26a1f30`.
Abstract algebra only; persistence is NOT established, no census
instantiation.

Proved:
1. Weierstrass: `1 - ∑ hᵢ ≤ ∏ (1 - hᵢ)` for `0 ≤ hᵢ ≤ 1`.
2. Log bracket `H + Q/2 ≤ -log ∏(1-hᵢ) ≤ H + Q/(2(1-hm))`
   as summation of the per-factor log bound, taken as an explicit
   hypothesis (the per-factor inequality itself is the analytic
   input; likewise the `(1-hm)^(H/hm)` form needs its per-factor
   rpow input and is not asserted here).
3. Geometric ESS identity and equicorrelated form.
-/

namespace SurvivalEssAlgebra

open Finset

theorem weierstrass {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (h1 : ∀ i ∈ s, h i ≤ 1) :
    1 - ∑ i ∈ s, h i ≤ ∏ i ∈ s, (1 - h i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ h a := h0 a (Finset.mem_insert_self a s)
    have ha1 : h a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hprod0 : 0 ≤ ∏ i ∈ s, (1 - h i) := by
      apply Finset.prod_nonneg
      intro i hi
      have := h1 i (Finset.mem_insert_of_mem hi)
      linarith
    have hprod1 : ∏ i ∈ s, (1 - h i) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro i hi
        have := h1 i (Finset.mem_insert_of_mem hi)
        linarith
      · intro i hi
        have := h0 i (Finset.mem_insert_of_mem hi)
        linarith
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul : h a * ∏ i ∈ s, (1 - h i) ≤ h a := by
      calc h a * ∏ i ∈ s, (1 - h i) ≤ h a * 1 :=
            mul_le_mul_of_nonneg_left hprod1 ha0
        _ = h a := mul_one _
    nlinarith [ih', hmul, hprod0, ha0, ha1]

/-- Log survival bracket, conditional on the per-factor log bound. -/
theorem log_bracket {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → ℝ) (hm : ℝ)
    (hlt : ∀ i ∈ s, h i < 1)
    (hfactor : ∀ i ∈ s,
      h i + (h i) ^ 2 / 2 ≤ -Real.log (1 - h i)
      ∧ -Real.log (1 - h i) ≤ h i + (h i) ^ 2 / (2 * (1 - hm))) :
    (∑ i ∈ s, h i) + (∑ i ∈ s, (h i) ^ 2) / 2
      ≤ -Real.log (∏ i ∈ s, (1 - h i))
    ∧ -Real.log (∏ i ∈ s, (1 - h i))
      ≤ (∑ i ∈ s, h i) + (∑ i ∈ s, (h i) ^ 2) / (2 * (1 - hm)) := by
  have hlog : Real.log (∏ i ∈ s, (1 - h i))
      = ∑ i ∈ s, Real.log (1 - h i) := by
    apply Real.log_prod
    intro i hi
    have hlt' := hlt i hi
    exact sub_ne_zero.mpr (ne_of_gt (by linarith : (1 : ℝ) > h i))
  have hsum : -Real.log (∏ i ∈ s, (1 - h i))
      = ∑ i ∈ s, (-Real.log (1 - h i)) := by
    rw [hlog, Finset.sum_neg_distrib]
  constructor
  · rw [hsum]
    have hle : ∑ i ∈ s, (h i + (h i) ^ 2 / 2)
        ≤ ∑ i ∈ s, (-Real.log (1 - h i)) :=
      Finset.sum_le_sum fun i hi => (hfactor i hi).1
    have heq : ∑ i ∈ s, (h i + (h i) ^ 2 / 2)
        = (∑ i ∈ s, h i) + (∑ i ∈ s, (h i) ^ 2) / 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
    linarith
  · rw [hsum]
    have hle : ∑ i ∈ s, (-Real.log (1 - h i))
        ≤ ∑ i ∈ s, (h i + (h i) ^ 2 / (2 * (1 - hm))) :=
      Finset.sum_le_sum fun i hi => (hfactor i hi).2
    have heq : ∑ i ∈ s, (h i + (h i) ^ 2 / (2 * (1 - hm)))
        = (∑ i ∈ s, h i) + (∑ i ∈ s, (h i) ^ 2) / (2 * (1 - hm)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
    linarith

/-- Cleared closed form for `T n = ∑_{k<n} (n-k) r^k`. -/
theorem T_cleared (r : ℝ) (n : ℕ) :
    (1 - r) ^ 2 * (∑ k ∈ Finset.range n, ((n : ℝ) - k) * r ^ k)
      = n * (1 - r) - r + r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hgeom : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
      have h := geom_sum_mul r n
      linarith [h]
    have hT : ∑ k ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ) - k) * r ^ k
        = (∑ k ∈ Finset.range n, ((n : ℝ) - k) * r ^ k)
          + (∑ k ∈ Finset.range n, r ^ k) + r ^ n := by
      rw [Finset.sum_range_succ]
      have hsplit : ∑ k ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - k) * r ^ k
          = (∑ k ∈ Finset.range n, ((n : ℝ) - k) * r ^ k)
            + ∑ k ∈ Finset.range n, r ^ k := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
      rw [hsplit]
      push_cast
      ring
    rw [hT]
    have h1 : (1 - r) ^ 2 * ((∑ k ∈ Finset.range n, ((n : ℝ) - k) * r ^ k)
        + (∑ k ∈ Finset.range n, r ^ k) + r ^ n)
        = (1 - r) ^ 2 * (∑ k ∈ Finset.range n, ((n : ℝ) - k) * r ^ k)
          + (1 - r) * ((∑ k ∈ Finset.range n, r ^ k) * (1 - r))
          + (1 - r) ^ 2 * r ^ n := by ring
    rw [h1, ih, hgeom]
    push_cast
    rw [pow_succ]
    ring

/-- Geometric phase ESS identity. -/
theorem ess_geometric {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ≠ 1) :
    1 + 2 * ∑ k ∈ Finset.Ico 1 n, (((n : ℝ) - k) / n) * r ^ k
      = (1 + r) / (1 - r) - 2 * r * (1 - r ^ n) / (n * (1 - r) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n ≠ 0)
  have hr0 : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  have hsplit : ∑ k ∈ Finset.range n, (((n : ℝ) - k) / n) * r ^ k
      = 1 + ∑ k ∈ Finset.Ico 1 n, (((n : ℝ) - k) / n) * r ^ k := by
    have h := Finset.sum_range_add_sum_Ico
      (fun k => (((n : ℝ) - k) / n) * r ^ k) hn
    simp only [Finset.range_one, Finset.sum_singleton] at h
    simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one,
      div_self hn0] at h
    exact h.symm
  have hT := T_cleared r n
  have hrange : ∑ k ∈ Finset.range n, (((n : ℝ) - k) / n) * r ^ k
      = (∑ k ∈ Finset.range n, ((n : ℝ) - k) * r ^ k) / n := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hgoal : 1 + 2 * ∑ k ∈ Finset.Ico 1 n, (((n : ℝ) - k) / n) * r ^ k
      = 2 * ((∑ k ∈ Finset.range n, ((n : ℝ) - k) * r ^ k) / n) - 1 := by
    rw [← hrange, hsplit]; ring
  rw [hgoal]
  field_simp
  linear_combination 2 * hT

/-- Equicorrelated ESS form. -/
theorem ess_equicorrelated {n : ℕ} (hn : 1 ≤ n) (rho : ℝ) :
    1 + 2 * ∑ k ∈ Finset.Ico 1 n, (((n : ℝ) - k) / n) * rho
      = 1 + (n - 1) * rho := by
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : n ≠ 0)
  have hsplit : ∑ k ∈ Finset.range n, (((n : ℝ) - k) / n) * rho
      = rho + ∑ k ∈ Finset.Ico 1 n, (((n : ℝ) - k) / n) * rho := by
    have h := Finset.sum_range_add_sum_Ico
      (fun k => (((n : ℝ) - k) / n) * rho) hn
    simp only [Finset.range_one, Finset.sum_singleton] at h
    rw [← h]
    field_simp
    ring
  have hsum : ∑ k ∈ Finset.range n, ((n : ℝ) - k) = n * (n + 1) / 2 := by
    have h1 : ∑ k ∈ Finset.range n, ((n : ℝ) - k)
        = n * n - ∑ k ∈ Finset.range n, (k : ℝ) := by
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 := Finset.sum_range_id_mul_two n
    rw [h1]
    have h3 : (∑ k ∈ Finset.range n, (k : ℝ)) = n * (n - 1) / 2 := by
      have h4 : ((∑ k ∈ Finset.range n, k : ℕ) : ℝ)
          = ∑ k ∈ Finset.range n, (k : ℝ) := by push_cast; ring
      rw [← h4]
      have h5 : (2 : ℝ) * ((∑ k ∈ Finset.range n, k : ℕ) : ℝ)
          = n * (n - 1) := by
        have := congrArg (fun m : ℕ => (m : ℝ)) h2
        push_cast at this
        rw [Nat.cast_sub hn] at this
        push_cast at this
        linarith [this]
      linarith
    rw [h3]
    push_cast
    ring
  have hrange : ∑ k ∈ Finset.range n, (((n : ℝ) - k) / n) * rho
      = (n + 1) / 2 * rho := by
    have : ∑ k ∈ Finset.range n, (((n : ℝ) - k) / n) * rho
        = (∑ k ∈ Finset.range n, ((n : ℝ) - k)) * rho / n := by
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [this, hsum]
    field_simp
  rw [hsplit] at hrange
  push_cast
  linear_combination 2 * hrange

end SurvivalEssAlgebra
