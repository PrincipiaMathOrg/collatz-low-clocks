import Mathlib.Tactic

-- Ramanujan path-pair, third staged slice (lean-533e12b257e2;
-- RamanujanBallExcessCore and RamanujanAlphaTailCore landed).
-- Distinct alpha recurrence / rho predecessor / boundedness
-- arithmetic. NOT established: identification with
-- B_s*v_s(H,u), concrete f_s unfolding, Ramanujan-sum
-- evaluation. Collatz not proved;
-- noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.RamanujanRecurrenceCore

open Finset

noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4 : ℝ) ^ i

theorem alpha_pos (i : ℕ) : 0 < alpha i := by
  unfold alpha
  positivity

theorem alpha_succ (i : ℕ) :
    alpha (i + 1) = (3 / 4) * alpha i := by
  unfold alpha
  rw [pow_succ]
  ring

theorem alpha_strictAnti : StrictAnti alpha := by
  apply strictAnti_nat_of_succ_lt
  intro i
  rw [alpha_succ]
  have h := alpha_pos i
  linarith

theorem alpha_sum_three :
    ∑ i ∈ range 3, alpha i = 37 / 64 := by
  norm_num [sum_range_succ, alpha]

noncomputable def rho (s v : ℕ) : ℝ :=
  if s ≤ v then 1 else if v + 1 = s then -1 / 2 else 0

theorem rho_pred (v : ℕ) : rho (v + 1) v = -1 / 2 := by
  unfold rho
  rw [if_neg (by omega), if_pos rfl]

theorem rho_abs_le_one (s v : ℕ) : |rho s v| ≤ 1 := by
  unfold rho
  split_ifs <;> norm_num

theorem rho_cases (s v : ℕ) :
    rho s v = 1 ∨ rho s v = -1 / 2 ∨ rho s v = 0 := by
  unfold rho
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end CollatzConjecture.RamanujanRecurrenceCore
