import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Conditional product bound + separation/Foster interface

Abstract conditional core: if per-step failure probabilities satisfy
`p i >= c / (K + i)` then survival `prod_{i<n} (1 - p i)` decays like
`((K+n)/K)^(-c)`. Separation-kernel / Foster inputs are explicit
hypotheses only; no pair-language data is claimed. Remaining density
exhaustion and both open steps remain unproved.
-/

namespace ConditionalProductBound

open Finset Real

/-- Harmonic sum dominates the log ratio (integral comparison, elementary). -/
theorem log_ratio_le_harmonic (K : ℝ) (hK : 0 < K) (n : ℕ) :
    Real.log ((K + n) / K) ≤ ∑ i ∈ range n, (1 : ℝ) / (K + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hKn : (0:ℝ) < K + n := by positivity
      have hstep : Real.log ((K + (n + 1 : ℕ)) / (K + n)) ≤ 1 / (K + n) := by
        have h1 : Real.log ((K + (n + 1 : ℕ)) / (K + n))
            = Real.log (1 + 1 / (K + n)) := by
          congr 1
          push_cast
          field_simp
          ring
        rw [h1]
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / (K + n) by positivity)
        linarith
      have hsplit : Real.log ((K + (n + 1 : ℕ)) / K)
          = Real.log ((K + n) / K) + Real.log ((K + (n + 1 : ℕ)) / (K + n)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        push_cast
        field_simp
      rw [sum_range_succ, hsplit]
      linarith [ih, hstep]

/-- Survival product bound: `p i >= c/(K+i)` gives polynomial decay. -/
theorem survival_le_rpow (p : ℕ → ℝ) (c K : ℝ) (hK : 0 < K) (hc : 0 ≤ c)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hge : ∀ i, c / (K + i) ≤ p i) (n : ℕ) :
    ∏ i ∈ range n, (1 - p i) ≤ ((K + n) / K) ^ (-c) := by
  have hprod : ∏ i ∈ range n, (1 - p i)
      ≤ Real.exp (-c * ∑ i ∈ range n, (1 : ℝ) / (K + i)) := by
    calc ∏ i ∈ range n, (1 - p i)
        ≤ ∏ i ∈ range n, Real.exp (-p i) := by
          induction n with
          | zero => simp
          | succ n ih =>
              rw [prod_range_succ, prod_range_succ]
              have h1 : (0:ℝ) ≤ 1 - p n := by linarith [hp1 n]
              have h2 : 1 - p n ≤ Real.exp (-p n) := by
                have h := Real.add_one_le_exp (-p n); linarith
              have h3 : (0:ℝ) ≤ ∏ i ∈ range n, (1 - p i) :=
                Finset.prod_nonneg (fun i _ => by linarith [hp1 i])
              exact mul_le_mul ih h2 h1 (le_trans h3 ih)
      _ = Real.exp (∑ i ∈ range n, (-p i)) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp (-c * ∑ i ∈ range n, (1 : ℝ) / (K + i)) := by
          apply Real.exp_le_exp.mpr
          have hsum : c * ∑ i ∈ range n, (1 : ℝ) / (K + i)
              ≤ ∑ i ∈ range n, p i := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro i _
            have hi : (0:ℝ) < K + i := by positivity
            have h := hge i
            rw [div_le_iff₀ hi] at h
            rw [mul_one_div, div_le_iff₀ hi]
            linarith [h]
          have hneg : ∑ i ∈ range n, (-p i) = -∑ i ∈ range n, p i := by
            rw [Finset.sum_neg_distrib]
          rw [hneg]
          linarith [hsum]
  have hlog := log_ratio_le_harmonic K hK n
  have hexp : Real.exp (-c * ∑ i ∈ range n, (1 : ℝ) / (K + i))
      ≤ ((K + n) / K) ^ (-c) := by
    have hpos : (0:ℝ) < (K + n) / K := by positivity
    rw [Real.rpow_def_of_pos hpos]
    apply Real.exp_le_exp.mpr
    have : c * Real.log ((K + n) / K)
        ≤ c * ∑ i ∈ range n, (1 : ℝ) / (K + i) :=
      mul_le_mul_of_nonneg_left hlog hc
    linarith
  exact le_trans hprod hexp

/-- Median contraction interface: iterated medians decay geometrically
under an explicit contraction hypothesis. -/
theorem median_iterate_le (m : ℕ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ i, m (i + 1) ≤ ρ * m i) (hm0 : 0 ≤ m 0) (n : ℕ) :
    m n ≤ ρ ^ n * m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc m (n + 1) ≤ ρ * m n := hcontract n
        _ ≤ ρ * (ρ ^ n * m 0) := by
            apply mul_le_mul_of_nonneg_left ih hρ
        _ = ρ ^ (n + 1) * m 0 := by ring

/-- Foster drift interface: a nonnegative potential with uniform
negative drift outside a bounded set cannot drift forever; here the
finite-horizon form: if `V (i+1) <= V i - ε` for all `i < n` and
`V n >= 0`, then `n * ε <= V 0`. Separation/Foster hypotheses that
would supply such drift (e.g. `E[1/d] >= c0`) are NOT proved here. -/
theorem foster_finite_horizon (V : ℕ → ℝ) (ε : ℝ) (n : ℕ)
    (hdrift : ∀ i < n, V (i + 1) ≤ V i - ε) (hVn : 0 ≤ V n) :
    n * ε ≤ V 0 := by
  have key : ∀ k ≤ n, V k ≤ V 0 - k * ε := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hdrift k (by omega)
        push_cast
        linarith
  have h := key n le_rfl
  push_cast at h ⊢
  linarith

/-- Separation event bound interface: if each first-return event has
probability at most `d` and there are `n` events, the union bound
`n * d` holds for any abstract nonnegative weights bounded by `d`. -/
theorem separation_union_bound (q : ℕ → ℝ) (d : ℝ) (n : ℕ)
    (hq : ∀ i < n, q i ≤ d) :
    ∑ i ∈ range n, q i ≤ n * d := by
  calc ∑ i ∈ range n, q i ≤ ∑ _i ∈ range n, d := by
        apply Finset.sum_le_sum
        intro i hi
        exact hq i (Finset.mem_range.mp hi)
    _ = n * d := by simp

end ConditionalProductBound
