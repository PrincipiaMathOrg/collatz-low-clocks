import Mathlib

/-!
Block-return cycling recurrence (conditional formalization).

Abstract interface for the all-merge lower bound: `A m` is a lower bound
after `m` blocks, each block contributing a merge term `q` and returning
with averaged factor `r` to retry. The recurrence inequality and the
sign conditions are explicit hypotheses; no probabilistic input is proved
here.
-/

namespace BlockReturnCyclingRecurrence

open Finset Filter Topology

/-- Sum form of the block-return lower bound:
if `A 0 ≥ 0` and `A (m+1) ≥ q + r * A m` with `q, r ≥ 0`, then
`A m ≥ q * ∑ i < m, r ^ i`. -/
theorem lower_bound_sum {A : ℕ → ℝ} {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hA0 : 0 ≤ A 0)
    (hrec : ∀ m, q + r * A m ≤ A (m + 1)) :
    ∀ m, q * ∑ i ∈ range m, r ^ i ≤ A m := by
  intro m
  induction m with
  | zero => simpa using hA0
  | succ m ih =>
      have hstep : q + r * (q * ∑ i ∈ range m, r ^ i) ≤ A (m + 1) :=
        le_trans (by
          have := mul_le_mul_of_nonneg_left ih hr
          linarith) (hrec m)
      have hsum : ∑ i ∈ range (m + 1), r ^ i
          = 1 + r * ∑ i ∈ range m, r ^ i := by
        rw [sum_range_succ']
        simp only [pow_zero, pow_succ, mul_sum]
        rw [add_comm]
        congr 1
        apply sum_congr rfl
        intro i _
        ring
      rw [hsum]
      have : q * (1 + r * ∑ i ∈ range m, r ^ i)
          = q + r * (q * ∑ i ∈ range m, r ^ i) := by ring
      rw [this]
      exact hstep

/-- Closed form of the block-return lower bound for `r ≠ 1`. -/
theorem lower_bound_closed {A : ℕ → ℝ} {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hr1 : r ≠ 1) (hA0 : 0 ≤ A 0)
    (hrec : ∀ m, q + r * A m ≤ A (m + 1)) :
    ∀ m, q * (1 - r ^ m) / (1 - r) ≤ A m := by
  intro m
  have h := lower_bound_sum hq hr hA0 hrec m
  rw [geom_sum_eq hr1] at h
  have heq : q * ((r ^ m - 1) / (r - 1)) = q * (1 - r ^ m) / (1 - r) := by
    field_simp
    ring
  rwa [heq] at h

/-- Threshold form: if `0 ≤ r < 1` and the limiting value `q / (1 - r)`
exceeds a threshold `t`, then some finite number of blocks already
forces `A m > t`. -/
theorem eventually_gt {A : ℕ → ℝ} {q r t : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hr1 : r < 1) (hA0 : 0 ≤ A 0)
    (hrec : ∀ m, q + r * A m ≤ A (m + 1))
    (ht : t < q / (1 - r)) :
    ∃ m, t < A m := by
  have hlim : Tendsto (fun m : ℕ => q * (1 - r ^ m) / (1 - r))
      atTop (𝓝 (q / (1 - r))) := by
    have hpow : Tendsto (fun m : ℕ => r ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1
    have := (tendsto_const_nhds (x := q)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)
    have hdiv := this.div_const (1 - r)
    simpa using hdiv
  have hev : ∀ᶠ m : ℕ in atTop, t < q * (1 - r ^ m) / (1 - r) :=
    hlim.eventually (Ioi_mem_nhds ht)
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨m, lt_of_lt_of_le hm
    (lower_bound_closed hq hr (ne_of_lt hr1) hA0 hrec m)⟩

/-- One-block consequence: after a single block the bound is at least `q`. -/
theorem one_block {A : ℕ → ℝ} {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hA0 : 0 ≤ A 0)
    (hrec : ∀ m, q + r * A m ≤ A (m + 1)) :
    q ≤ A 1 := by
  have h := lower_bound_sum hq hr hA0 hrec 1
  simpa using h

end BlockReturnCyclingRecurrence
