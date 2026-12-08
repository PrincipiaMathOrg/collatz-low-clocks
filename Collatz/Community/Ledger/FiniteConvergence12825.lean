import Collatz.Community.Ledger.DyadicConvergenceChecks
import Collatz.Community.Ledger.FiniteConvergence6725

/-!
# Extending verified convergence through 12825 by checking only new odd starts

New even starts halve into the previous range. The generic extension theorem
accounts for one extra ordinary clock, giving a uniform bound of 301.
-/

namespace CollatzConjecture.FiniteConvergence12825

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem odd_check_6726_12825 :
    DyadicConvergenceChecks.oddIntervalCheck 300 6726 6100 = true := by decide

theorem check_1_12825 : FiniteConvergence.intervalCheck 301 1 12825 = true :=
  DyadicConvergenceChecks.intervalCheck_extend_by_odds
    (H := 300) (B := 6725) (N := 12825) (by decide) (by decide)
    FiniteConvergence6725.check_1_6725 odd_check_6726_12825

theorem bounded_hit_le_12825 (n : ℕ) (hn : 0 < n) (hB : n ≤ 12825) :
    ∃ k ≤ 301, collatzStep^[k] n = 1 :=
  FiniteConvergence.bounded_hit_of_intervalCheck check_1_12825 (by omega) (by omega)

theorem reachesOne_le_12825 (n : ℕ) (hn : 0 < n) (hB : n ≤ 12825) :
    ReachesOne n := by
  obtain ⟨k, _, hk⟩ := bounded_hit_le_12825 n hn hB
  exact ⟨k, hk⟩

theorem cycleRoot_eq_one_of_cycleValue_le_12825 {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hB : cycleValue w ≤ 12825) :
    cycleRoot w = 1 :=
  PeriodicStateConvergence.cycleRoot_eq_one_of_finite_convergence
    reachesOne_le_12825 ha hd hi hB

theorem nontrivial_cycleValue_gt_12825 {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    12825 < cycleValue w :=
  PeriodicStateConvergence.nontrivial_cycleValue_gt_of_finite_convergence
    reachesOne_le_12825 ha hd hi hne

#print axioms odd_check_6726_12825
#print axioms check_1_12825
#print axioms bounded_hit_le_12825
#print axioms reachesOne_le_12825
#print axioms cycleRoot_eq_one_of_cycleValue_le_12825
#print axioms nontrivial_cycleValue_gt_12825

end CollatzConjecture.FiniteConvergence12825
