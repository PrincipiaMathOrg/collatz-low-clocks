import Mathlib.Tactic

-- Ramanujan path-pair, second staged slice (lean-533e12b257e2).
-- Distinct alpha-tail / rho-case arithmetic.
-- NOT established: identification with B_s*v_s(H,u), concrete
-- f_s unfolding, Ramanujan-sum evaluation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.RamanujanAlphaTailCore

open Finset

noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4 : ℝ) ^ i

theorem alpha_zero : alpha 0 = 1 / 4 := by unfold alpha; norm_num
theorem alpha_one : alpha 1 = 3 / 16 := by unfold alpha; norm_num
theorem alpha_two : alpha 2 = 9 / 64 := by unfold alpha; norm_num

theorem alpha_le_quarter (i : ℕ) : alpha i ≤ 1 / 4 := by
  unfold alpha
  have h : (3 / 4 : ℝ) ^ i ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Finite alpha tail form: partial sums stay below 1. -/
theorem alpha_sum_lt_one (n : ℕ) :
    ∑ i ∈ range n, alpha i < 1 := by
  have h : ∑ i ∈ range n, alpha i = 1 - (3 / 4 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      unfold alpha
      have e : (3 / 4 : ℝ) ^ (n + 1) = (3 / 4) * (3 / 4) ^ n := by ring
      rw [e]; ring
  rw [h]
  have : (0 : ℝ) < (3 / 4) ^ n := by positivity
  linarith

noncomputable def rho (s v : ℕ) : ℝ :=
  if s ≤ v then 1 else if v + 1 = s then -1 / 2 else 0

theorem rho_diag (s : ℕ) : rho s s = 1 := by
  unfold rho; rw [if_pos (le_refl s)]

theorem rho_succ_val (s : ℕ) : rho s (s + 1) = 1 := by
  unfold rho; rw [if_pos (by omega)]

theorem rho_zero_succ (v : ℕ) : rho (v + 2) v = 0 := by
  unfold rho; rw [if_neg (by omega), if_neg (by omega)]

theorem excess_bounds_exact :
    (15 : ℝ) / 100 < 9 / 7 ∧ (9 : ℝ) / 7 < 2 := by norm_num

end CollatzConjecture.RamanujanAlphaTailCore
