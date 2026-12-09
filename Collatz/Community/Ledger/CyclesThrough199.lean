import Collatz.Community.Ledger.CycleHeightGap
import Collatz.Community.Ledger.FiniteConvergence6725
import Collatz.Community.Ledger.CycleWordPowers

/-!
# Integral cycle words through 199 odd steps

The new finite interval certificate through 6725 discharges the low-state
premise in the existing generic multiplier proof. The multiplier test at
length 200 fails; no counterexample to Collatz is asserted by that failure.
-/

namespace CollatzConjecture.CyclesThrough199

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem gapCheck_6725_199 : CycleHeightGap.gapCheck 6725 199 = true := by decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem gap_at_200_fails :
    ¬((3 * 6725 + 1 : ℕ)^200 <
      6725^200 * 2^(CycleHeightGap.firstSum 200)) := by decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem gap_at_147_fails_6724 :
    ¬((3 * 6724 + 1 : ℕ)^147 <
      6724^147 * 2^(CycleHeightGap.firstSum 147)) := by decide


theorem lowConverges : CycleHeightGap.LowConverges 6725 :=
  FiniteConvergence6725.reachesOne_le_6725

theorem cycleValue_reachesOne_length_le_199 (w : List ℕ)
    (hlen : w.length ≤ 199) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    ReachesOne (cycleValue w) :=
  CycleHeightGap.cycleValue_reachesOne_of_gapCheck lowConverges
    gapCheck_6725_199 w hlen hpos hd hi

theorem root_length_le_199 (w : List ℕ) (hlen : w.length ≤ 199)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  CycleHeightGap.root_eq_one_of_gapCheck lowConverges
    gapCheck_6725_199 w hlen hpos hd hi

theorem nontrivial_multiplier_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    6725 ^ w.length * 2 ^ w.sum ≤ (3 * 6725 + 1 : ℕ) ^ w.length := by
  have hbad : ¬ReachesOne (cycleValue w) := by
    intro hreach
    exact hne (PeriodicStateConvergence.cycleRoot_eq_one_of_reachesOne_cycleValue
      hpos hd hi hreach)
  exact CycleHeightGap.closed_affine_multiplier_bound lowConverges
    (affineWord_of_integral_root hd hi) hpos (cycleValue_pos hd hi) hbad

theorem root_one_power_of_base_length_le_199 {w : List ℕ} (hw : w ≠ [])
    (r : ℕ) (hlen : w.length ≤ 199) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator (CycleWordPowers.wordPower w r))
    (hi : (cycleRoot (CycleWordPowers.wordPower w r)).den = 1) :
    cycleRoot (CycleWordPowers.wordPower w r) = 1 := by
  rw [CycleWordPowers.root_power_eq_base hw r hd hi]
  exact root_length_le_199 w hlen hpos
    (CycleWordPowers.denominator_pos_base hw r hd hi)
    (CycleWordPowers.integral_base hw r hd hi)

theorem integral_exclusion_of_length_ge_200
    (hlong : ∀ w : List ℕ, 200 ≤ w.length → (∀ a ∈ w, 0 < a) →
      w.length < w.sum → w.sum < 2 * w.length →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  intro w _ hpos hd hi
  by_cases hshort : w.length ≤ 199
  · exact root_length_le_199 w hshort hpos hd hi
  · by_contra hroot
    obtain ⟨hlo, hhi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
    exact hroot (hlong w (by omega) hpos hlo hhi hd hi)

theorem integral_exclusion_of_power_primitive_length_ge_200
    (hlong : ∀ w : List ℕ, 200 ≤ w.length → (∀ a ∈ w, 0 < a) →
      CycleWordPowers.PowerPrimitive w → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w →
      (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply CycleWordPowers.integral_exclusion_of_power_primitive
  intro w _ hpos hprim hd hi
  by_cases hshort : w.length ≤ 199
  · exact root_length_le_199 w hshort hpos hd hi
  · by_contra hroot
    obtain ⟨hlo, hhi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
    exact hroot (hlong w (by omega) hpos hprim hlo hhi hd hi)

#print axioms gapCheck_6725_199
#print axioms gap_at_200_fails
#print axioms gap_at_147_fails_6724
#print axioms lowConverges
#print axioms cycleValue_reachesOne_length_le_199
#print axioms root_length_le_199
#print axioms nontrivial_multiplier_bound
#print axioms root_one_power_of_base_length_le_199
#print axioms integral_exclusion_of_length_ge_200
#print axioms integral_exclusion_of_power_primitive_length_ge_200

end CollatzConjecture.CyclesThrough199
