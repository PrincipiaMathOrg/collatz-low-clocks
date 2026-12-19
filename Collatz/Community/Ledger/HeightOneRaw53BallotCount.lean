import Collatz.Community.Ledger.HeightOneAffineBallot
import Collatz.Community.Ledger.HeightOneFiniteEndpointUnion
import Collatz.Community.Ledger.HeightOneSignedBallotBudget
import Collatz.Community.Ledger.HeightOneSignedBallotEndpoints

namespace CollatzConjecture.HeightOneRaw53BallotCount

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Finset FullHorizonOccupancy
open Row314Raw53NativePhases (Row rows raw)
open Row314RegisteredCarryCharts (buyer)

def lowerSet (q : Row) (s h : ℕ) : Finset ℕ :=
  (range (2^50000)).filter (fun t =>
    prefixPass (HeightOnePrefixCount.g (2^2131)) 50000
      (buyer (raw q (s + 3^h*t))) = true)

def upperSet (q : Row) (s h : ℕ) : Finset ℕ :=
  (range (2^50000)).filter (fun t =>
    prefixPass (HeightOnePrefixCount.g (9*2^2131)) 50000
      (9 * buyer (raw q (s + 3^h*t)) - 1) = true)

/-- Each row may use its own trit progression, with the same free parameter t. -/
def survivors (s h : Row → ℕ) : Finset ℕ :=
  HeightOneFiniteEndpointUnion.exceptional
    (fun q => lowerSet q (s q) (h q) ∪ upperSet q (s q) (h q)) rows

theorem original_membership (s h : Row → ℕ) (t : ℕ) :
    t ∈ survivors s h ↔ ∃ q ∈ rows,
      t ∈ lowerSet q (s q) (h q) ∨ t ∈ upperSet q (s q) (h q) := by
  unfold survivors
  rw [HeightOneFiniteEndpointUnion.member]
  simp only [Finset.mem_union]

private theorem exponentCheck : rows.all (fun q => decide (q.1+8 ≤ 50000)) = true := by
  decide +kernel

private theorem pair_bound {q : Row} (hq : q ∈ rows) (s h : ℕ) :
    (3^30000 * 2^20000) * (lowerSet q s h ∪ upperSet q s h).card ≤
      (2 * 2^(q.1+8)) * 5^50000 := by
  have e_le : q.1 + 8 ≤ 5 * 10000 :=
    of_decide_eq_true (List.all_eq_true.mp exponentCheck q hq)
  have three : Odd (3:ℕ) := ⟨1,rfl⟩
  have lo := HeightOneAffineBallot.weighted_affine_bound
    (C := 2^2131) (m := 10000) (a := buyer (raw q s)) (u := 3^(21+h))
    (Nat.pow_pos (show 0 < (2:ℕ) from Nat.succ_pos 1)) (Nat.succ_pos 9999) HeightOneSignedBallotBudget.lower_gate
    e_le (by first | exact three.pow | exact three.pow _)
  have hi := HeightOneAffineBallot.weighted_affine_bound
    (C := 9*2^2131) (m := 10000) (a := 9 * buyer (raw q s) - 1) (u := 3^(23+h))
    (Nat.mul_pos (Nat.succ_pos 8) (Nat.pow_pos (Nat.succ_pos 1))) (Nat.succ_pos 9999)
    HeightOneSignedBallotBudget.upper_gate e_le (by first | exact three.pow | exact three.pow _)
  have lowerForm : lowerSet q s h = (range (2^50000)).filter (fun t =>
      prefixPass (HeightOnePrefixCount.g (2^2131)) 50000
        (buyer (raw q s) + 2^(q.1+8) * 3^(21+h) * t) = true) := by
    apply Finset.filter_congr
    intro t _
    rw [HeightOneSignedBallotEndpoints.lower hq]
  have upperForm : upperSet q s h = (range (2^50000)).filter (fun t =>
      prefixPass (HeightOnePrefixCount.g (9*2^2131)) 50000
        ((9 * buyer (raw q s) - 1) + 2^(q.1+8) * 3^(23+h) * t) = true) := by
    apply Finset.filter_congr
    intro t _
    rw [HeightOneSignedBallotEndpoints.upper hq]
  calc
    _ ≤ (3^30000 * 2^20000) * ((lowerSet q s h).card + (upperSet q s h).card) :=
      Nat.mul_le_mul_left _ (Finset.card_union_le ..)
    _ ≤ 2^(q.1+8) * 5^50000 + 2^(q.1+8) * 5^50000 := by
      rw [Nat.mul_add, lowerForm, upperForm]
      exact Nat.add_le_add lo hi
    _ = _ := by rw [two_mul, Nat.add_mul]

theorem original_fraction (s h : Row → ℕ) :
    2^1377 * (survivors s h).card ≤ 2^50000 := by
  apply HeightOneSignedBallotBudget.fraction_of_weighted
  unfold survivors
  rw [← HeightOneSignedBallotEndpoints.total_fibre_weight]
  exact HeightOneFiniteEndpointUnion.weighted_union rows
    (fun q => lowerSet q (s q) (h q) ∪ upperSet q (s q) (h q))
    (fun q => 2 * 2^(q.1+8)) (3^30000 * 2^20000) (5^50000)
    (fun q hq => pair_bound hq (s q) (h q))

#print axioms original_membership
#print axioms original_fraction
end CollatzConjecture.HeightOneRaw53BallotCount
