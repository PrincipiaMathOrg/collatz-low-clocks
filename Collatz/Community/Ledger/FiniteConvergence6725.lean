import Collatz.Community.Ledger.FiniteConvergence

/-!
# Extending the ordinary convergence certificate through 6725

Only the new interval 4097 through 6725 is recomputed. The existing certificate
through 4096 and the proved interval concatenation theorem supply the full range.
-/

namespace CollatzConjecture.FiniteConvergence6725

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem check_4097_6725 :
    FiniteConvergence.intervalCheck 300 4097 2629 = true := by decide

theorem check_1_6725 : FiniteConvergence.intervalCheck 300 1 6725 = true :=
  FiniteConvergence.intervalCheck_concat
    (H := 300) (lo := 1) (a := 4096) (b := 2629)
    FiniteConvergence.check_1_4096 check_4097_6725

theorem bounded_hit_le_6725 (n : ℕ) (hn : 0 < n) (hB : n ≤ 6725) :
    ∃ k ≤ 300, collatzStep^[k] n = 1 :=
  FiniteConvergence.bounded_hit_of_intervalCheck check_1_6725 (by omega) (by omega)

theorem reachesOne_le_6725 (n : ℕ) (hn : 0 < n) (hB : n ≤ 6725) :
    ReachesOne n := by
  obtain ⟨k, _, hk⟩ := bounded_hit_le_6725 n hn hB
  exact ⟨k, hk⟩

theorem cycleRoot_eq_one_of_cycleValue_le_6725 {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hB : cycleValue w ≤ 6725) :
    cycleRoot w = 1 :=
  PeriodicStateConvergence.cycleRoot_eq_one_of_finite_convergence
    reachesOne_le_6725 ha hd hi hB

theorem nontrivial_cycleValue_gt_6725 {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    6725 < cycleValue w :=
  PeriodicStateConvergence.nontrivial_cycleValue_gt_of_finite_convergence
    reachesOne_le_6725 ha hd hi hne

#print axioms check_4097_6725
#print axioms check_1_6725
#print axioms bounded_hit_le_6725
#print axioms reachesOne_le_6725
#print axioms cycleRoot_eq_one_of_cycleValue_le_6725
#print axioms nontrivial_cycleValue_gt_6725

end CollatzConjecture.FiniteConvergence6725
