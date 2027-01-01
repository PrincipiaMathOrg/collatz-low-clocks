import Mathlib.Tactic

-- Ramanujan path-pair, fifth staged slice
-- (lean-533e12b257e2; RamanujanBallExcessCore,
-- RamanujanAlphaTailCore, RamanujanRecurrenceCore,
-- RamanujanIdentificationCore landed).
-- Distinct alpha values and excess-chain interfaces.
-- NOT established: identification with B_s*v_s(H,u),
-- concrete f_s unfolding, Ramanujan-sum evaluation,
-- S_s <= 0.15, E_s <= 9/7, Shield Q(B).
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.RamanujanExcessCore

open Finset

noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4 : ℝ) ^ i

theorem alpha_five : alpha 5 = 243 / 4096 := by
  unfold alpha; norm_num

theorem alpha_six : alpha 6 = 729 / 16384 := by
  unfold alpha; norm_num

theorem alpha_sum_five :
    ∑ i ∈ range 5, alpha i = 781 / 1024 := by
  norm_num [sum_range_succ, alpha]

/-- Alpha ratio: consecutive weights have ratio 3/4 in
    multiplicative form. -/
theorem alpha_ratio (i : ℕ) :
    4 * alpha (i + 1) = 3 * alpha i := by
  unfold alpha
  rw [pow_succ]
  ring

noncomputable def rho (s v : ℕ) : ℝ :=
  if s ≤ v then 1 else if v + 1 = s then -1 / 2 else 0

/-- Squared rho is at most 1 in all cases. -/
theorem rho_sq_le_one (s v : ℕ) : rho s v ^ 2 ≤ 1 := by
  unfold rho
  split_ifs <;> norm_num

/-- Weighted rho bound: an alpha weight times rho is at
    most the weight in absolute value, as a form. -/
theorem alpha_rho_abs_le (i s v : ℕ) :
    |alpha i * rho s v| ≤ alpha i := by
  have hα : 0 ≤ alpha i := by
    unfold alpha; positivity
  have hρ : |rho s v| ≤ 1 := by
    unfold rho
    split_ifs <;> norm_num
  rw [abs_mul, abs_of_nonneg hα]
  exact mul_le_of_le_one_right hα hρ

/-- Excess-chain interface: S <= 3/20 and the implication
    to E <= 9/7 (explicit, unproved) give E <= 9/7. -/
theorem excess_chain_form {S E : ℝ}
    (hS : S ≤ 3 / 20)
    (himp : S ≤ 3 / 20 → E ≤ 9 / 7) :
    E ≤ 9 / 7 :=
  himp hS

/-- Shield interface: E <= 9/7 plus the explicit implication
    to the Shield bound gives the Shield bound. Form only. -/
theorem shield_form {E Q : ℝ}
    (hE : E ≤ 9 / 7)
    (himp : E ≤ 9 / 7 → Q ≤ 9 / 7) :
    Q ≤ 9 / 7 :=
  himp hE

end CollatzConjecture.RamanujanExcessCore
