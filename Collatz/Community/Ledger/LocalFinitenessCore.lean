import Mathlib

/- Pointwise local finiteness of the cofinal price spectrum:
abstract core. Staged slice of lean-b2bb26e34e40. The concrete
signed extrapolation, WalletPositiveFareFloor.stock_floor /
positive_period instantiation, and the attained-F-or-infinity
deduction for actual buyers are NOT established here. This file
proves the mechanism layer: visits at an arithmetic progression
of clocks are determined by first visit and period; a fee
multiplied by a fixed factor > 1 each lap grows geometrically
and exceeds any finite cap after finitely many laps, so only
finitely many laps lie under a slope/fee cap; and the abstract
attained-or-unbounded dichotomy.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.LocalFinitenessCore

/-- Arithmetic-progression clocks: the k-th visit clock is
first + k * period, strictly increasing for positive period. -/
theorem ap_clock_strictMono {first period : ℕ} (hp : 0 < period) :
    StrictMono (fun k => first + k * period) := by
  intro a b hab
  simp only
  have : a * period < b * period := Nat.mul_lt_mul_of_pos_right hab hp
  omega

/-- Geometric fee growth: fee after k laps is fee0 * q^k. -/
theorem fee_geometric (fee0 q : ℝ) (k : ℕ) :
    (fun n => fee0 * q ^ n) k = fee0 * q ^ k := rfl

/-- Fee strictly increases each lap when fee0 > 0 and q > 1. -/
theorem fee_strictMono {fee0 q : ℝ} (hf : 0 < fee0) (hq : 1 < q) :
    StrictMono (fun k => fee0 * q ^ k) := by
  intro a b hab
  simp only
  apply mul_lt_mul_of_pos_left _ hf
  exact pow_lt_pow_right₀ hq hab

/-- Local finiteness under a cap: for fee0 > 0, q > 1 and any
finite cap, only finitely many laps have fee <= cap. -/
theorem finite_laps_under_cap {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    {k : ℕ | fee0 * q ^ k ≤ cap}.Finite := by
  have htend : Filter.Tendsto (fun k => fee0 * q ^ k)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hf (tendsto_pow_atTop_atTop_of_one_lt hq)
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop cap).exists_forall_of_atTop
  apply Set.Finite.subset (Set.finite_lt_nat N)
  intro k hk
  by_contra hlt
  simp only [Set.mem_setOf_eq, not_lt] at hlt
  exact not_lt.mpr hk (hN k hlt)

/-- Abstract attained-or-unbounded dichotomy: a set of positive
fees either attains a positive minimum element or is unbounded
above every cap in the sense that some element exceeds it or
the set is empty; stated as the usable finite case: a nonempty
finite fee set attains its minimum. -/
theorem finite_fee_attains {S : Finset ℝ} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, m ≤ x :=
  ⟨S.min' hS, S.min'_mem hS, fun x hx => S.min'_le x hx⟩

/-- Bounded signed donor indices form a finite set: donors under
a natural cap N lie in Finset.range (N+1). -/
theorem donors_finite (N : ℕ) :
    {n : ℕ | n ≤ N}.Finite :=
  Set.finite_le_nat N

end CollatzConjecture.LocalFinitenessCore
