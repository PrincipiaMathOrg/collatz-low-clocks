import Collatz.Community.Ledger.LocalFinitenessVisitCore

/- Local finiteness (lean-b2bb26e34e40), staged fourth slice.
   Cap-exceedance and clock lower-bound layer over the landed
   visit core: a geometric fee eventually exceeds any cap, every
   later lap also exceeds it, visit clocks dominate their lap
   index, and the capped visit clocks form a finite set. NOT
   established here: the signed extrapolation, stock_floor /
   positive_period instantiation, or attained F in situ.
   Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessCapCore

open CollatzConjecture.LocalFinitenessVisitCore

/-- A geometric fee eventually exceeds any cap. -/
theorem fee_eventually_gt_cap {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    ∃ k : ℕ, cap < fee0 * q ^ k := by
  obtain ⟨N, hN⟩ := (capped_visits_finite hf hq).bddAbove
  refine ⟨N + 1, ?_⟩
  by_contra hle
  push_neg at hle
  have : N + 1 ≤ N := hN hle
  omega

/-- Once the fee exceeds the cap, every later lap does too. -/
theorem fee_gt_cap_of_le {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) {k m : ℕ} (hkm : k ≤ m)
    (hk : cap < fee0 * q ^ k) :
    cap < fee0 * q ^ m := by
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · exact hk
  · exact lt_trans hk (fee_strictMono hf hq hlt)

/-- Visit clocks dominate their lap index when the period is
    at least one. -/
theorem visit_clock_ge_index {a period k : ℕ} (hp : 1 ≤ period) :
    k ≤ a + k * period := by
  have h : k * 1 ≤ k * period := Nat.mul_le_mul_left k hp
  omega

/-- Capped visit clocks form a finite set. -/
theorem capped_clocks_finite {a period : ℕ} {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    ((fun k : ℕ => a + k * period) ''
      {k : ℕ | fee0 * q ^ k ≤ cap}).Finite :=
  (capped_visits_finite hf hq).image _

/-- Fee ratio between consecutive laps is exactly q. -/
theorem fee_succ (fee0 q : ℝ) (k : ℕ) :
    fee0 * q ^ (k + 1) = (fee0 * q ^ k) * q := by
  rw [pow_succ]
  ring

/-- Package: some lap exceeds the cap and its visit clock is
    at least its index. -/
theorem cap_clock_package {a period : ℕ} {fee0 q cap : ℝ}
    (hp : 1 ≤ period) (hf : 0 < fee0) (hq : 1 < q) :
    ∃ k : ℕ, cap < fee0 * q ^ k ∧ k ≤ a + k * period := by
  obtain ⟨k, hk⟩ := fee_eventually_gt_cap hf hq
  exact ⟨k, hk, visit_clock_ge_index hp⟩

end CollatzConjecture.LocalFinitenessCapCore
