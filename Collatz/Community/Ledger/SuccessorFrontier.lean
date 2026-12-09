import Collatz.Community.Ledger.SuccessorCycle
import Collatz.Community.Ledger.SuccessorArithmetic
import Collatz.Community.Ledger.CycleFrontierMillion

/-!
# An unconditional 3631-step lower bound for nontrivial integral cycle words

The successor-dependent multiplier estimate uses the already certified million
state convergence floor. Two exact numerical certificates give a contiguous
length exclusion, without a primitive-word hypothesis.
-/

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

namespace CollatzConjecture.SuccessorPacking

open BinaryAlphabet

/-- The new multiplier bound for every nontrivial integral word, without a
primitive-word or phase-injectivity premise. -/
theorem nontrivial_successor_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    (1000000 : ℕ) ^ w.length * 2 ^ (2 * w.sum) ≤ 9000005 ^ w.length := by
  apply cycle_successor_bound w hpos hd hi 1000000 (by decide)
  intro i
  exact (CycleFrontierMillion.nontrivial_phase_above_million w hpos hd hi hne i).le

theorem nontrivial_sum_ratio (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 2966 * w.sum < 4701 * w.length := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  exact successor_slope (List.length_pos_iff.mpr hw)
    (nontrivial_successor_bound w hpos hd hi hne)

theorem nontrivial_length_ge_3631 (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 3631 ≤ w.length := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have hden : (3 : ℕ) ^ w.length < 2 ^ w.sum := by exact_mod_cast sub_pos.mp hd
  exact length_ge_3631_of_successor_bound (List.length_pos_iff.mpr hw) hden
    (nontrivial_successor_bound w hpos hd hi hne)

theorem root_length_le_3630 (w : List ℕ) (hlen : w.length ≤ 3630)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  by_contra hne
  have hk := nontrivial_length_ge_3631 w hpos hd hi hne
  omega

theorem nontrivial_one_density (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 1231 * w.length < 2966 * w.count 1 := by
  have hm := CycleCounterexampleReduction.twice_length_le_sum_add_count_one w hpos
  have hs := nontrivial_sum_ratio w hpos hd hi hne
  omega

theorem nontrivial_count_one_ge_1507 (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 1507 ≤ w.count 1 := by
  have hk := nontrivial_length_ge_3631 w hpos hd hi hne
  have hc := nontrivial_one_density w hpos hd hi hne
  omega

theorem root_eq_one_of_count_one_le_1506 (w : List ℕ)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hcount : w.count 1 ≤ 1506) : cycleRoot w = 1 := by
  by_contra hne
  have hc := nontrivial_count_one_ge_1507 w hpos hd hi hne
  omega

/-- The remaining unrestricted cycle obligation may start at length 3631.
The long-word premise is explicit and remains an open problem. -/
theorem integral_exclusion_of_length_ge_3631
    (hlong : ∀ w : List ℕ, 3631 ≤ w.length → (∀ a ∈ w, 0 < a) →
      w.length < w.sum → w.sum < 2 * w.length →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  intro w _ hpos hd hi
  by_cases hshort : w.length ≤ 3630
  · exact root_length_le_3630 w hshort hpos hd hi
  · by_contra hroot
    obtain ⟨hlo, hhi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
    exact hroot (hlong w (by omega) hpos hlo hhi hd hi)

#print axioms nontrivial_successor_bound
#print axioms nontrivial_sum_ratio
#print axioms nontrivial_length_ge_3631
#print axioms root_length_le_3630
#print axioms nontrivial_one_density
#print axioms nontrivial_count_one_ge_1507
#print axioms root_eq_one_of_count_one_le_1506
#print axioms integral_exclusion_of_length_ge_3631

end CollatzConjecture.SuccessorPacking
