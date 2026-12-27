import Mathlib.Tactic

-- Ramanujan path-pair, sixth staged slice
-- (lean-533e12b257e2; five prior Ramanujan slices landed).
-- Distinct alpha values and Ramanujan-sum interfaces.
-- NOT established: identification with B_s*v_s(H,u),
-- concrete f_s unfolding, Ramanujan-sum evaluation,
-- S_s <= 0.15, E_s <= 9/7, Shield Q(B).
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.RamanujanSumCore

open Finset

noncomputable def alpha (i : ℕ) : ℝ := (1 / 4) * (3 / 4 : ℝ) ^ i

theorem alpha_seven : alpha 7 = 2187 / 65536 := by
  unfold alpha; norm_num

theorem alpha_eight : alpha 8 = 6561 / 262144 := by
  unfold alpha; norm_num

theorem alpha_sum_six :
    ∑ i ∈ range 6, alpha i = 3367 / 4096 := by
  norm_num [sum_range_succ, alpha]

/-- Alpha tail bound form: the finite tail from n to n+k is
    at most alpha n * 4 * (1 - (3/4)^k) shape via the exact
    geometric identity, stated for k = 1. -/
theorem alpha_tail_one (n : ℕ) :
    alpha n = 4 * (alpha n - alpha (n + 1)) := by
  unfold alpha
  rw [pow_succ]
  ring

noncomputable def rho (s v : ℕ) : ℝ :=
  if s ≤ v then 1 else if v + 1 = s then -1 / 2 else 0

/-- Rho at equal adjacent thresholds differs by 3/2. -/
theorem rho_jump (s : ℕ) :
    rho (s + 1) (s + 1) - rho (s + 1) s = 3 / 2 := by
  unfold rho
  rw [if_pos (le_refl _), if_neg (by omega), if_pos rfl]
  norm_num

/-- Ramanujan-sum interface: evaluation c/N identified with
    the expectation, as a form with both inputs explicit. -/
theorem rsum_form {c N expectation B v : ℝ}
    (heval : c / N = expectation)
    (hident : expectation = B * v) :
    c / N = B * v := by
  rw [heval, hident]

/-- Ball-excess conjunction form: Claim B bound plus the
    excess bound jointly, both explicit. -/
theorem claimB_excess_form {bound excess : ℝ}
    (hbound : bound ≤ 1) (hexcess : excess ≤ 9 / 7) :
    bound ≤ 1 ∧ excess ≤ 9 / 7 :=
  ⟨hbound, hexcess⟩

end CollatzConjecture.RamanujanSumCore
