import Collatz.Community.Ledger.LocalFinitenessBoundCore

/- Pointwise local finiteness (lean-b2bb26e34e40), staged third
   slice. Arithmetic-progression visit clocks and geometric fee
   composition over the landed bound core: visits at clocks
   a + k * period are strictly increasing in the lap k when the
   period is positive, consecutive visit clocks differ by exactly
   the period, the fee after k laps at factor q is fee0 * q^k and
   strictly increases when fee0 > 0 and q > 1, and capped visit
   laps are finite. NOT established: signed extrapolation,
   WalletPositiveFareFloor.stock_floor / positive_period
   instantiation, or attained F in situ. Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessVisitCore

open CollatzConjecture.LocalFinitenessBoundCore

/-- Visit clocks a + k * period are strictly increasing in k
    when the period is positive. -/
theorem visit_clock_strictMono {a period : ℕ} (hp : 0 < period) :
    StrictMono (fun k : ℕ => a + k * period) := by
  intro x y hxy
  simp only
  have h : x * period < y * period :=
    (Nat.mul_lt_mul_right hp).mpr hxy
  omega

/-- Consecutive visit clocks differ by exactly the period. -/
theorem visit_clock_succ (a period k : ℕ) :
    a + (k + 1) * period = (a + k * period) + period := by
  ring

/-- Geometric fee strictly increases per lap when fee0 > 0
    and q > 1. -/
theorem fee_strictMono {fee0 q : ℝ} (hf : 0 < fee0) (hq : 1 < q) :
    StrictMono (fun k : ℕ => fee0 * q ^ k) := by
  intro x y hxy
  simp only
  apply mul_lt_mul_of_pos_left _ hf
  exact pow_lt_pow_right₀ hq hxy

/-- Capped geometric-fee visit laps are finite (restated from
    the landed bound core in visit-clock form). -/
theorem capped_visits_finite {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    {k : ℕ | fee0 * q ^ k ≤ cap}.Finite :=
  visit_laps_finite hf hq

/-- Fee after k + m laps factors through the fee after k laps. -/
theorem fee_add_laps (fee0 q : ℝ) (k m : ℕ) :
    fee0 * q ^ (k + m) = (fee0 * q ^ k) * q ^ m := by
  rw [pow_add]
  ring

end CollatzConjecture.LocalFinitenessVisitCore
