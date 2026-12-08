import Collatz.Community.Ledger.CycleHeightGap
import Collatz.Community.Ledger.FiniteConvergence
import Collatz.Community.Ledger.CycleWordPowers

/-!
# Integral cycle words through 146 odd steps

The exact convergence certificate through 4096 discharges the finite premise in
CycleHeightGap. All statements concern actual positive-exponent integral roots.
-/

namespace CollatzConjecture.CyclesThrough146

theorem lowConverges : CycleHeightGap.LowConverges 4096 :=
  FiniteConvergence.reachesOne_le_4096

theorem cycleValue_reachesOne_length_le_146 (w : List ℕ)
    (hlen : w.length ≤ 146) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    ReachesOne (cycleValue w) :=
  CycleHeightGap.cycleValue_reachesOne_length_le_146 lowConverges w hlen hpos hd hi

theorem root_length_le_146 (w : List ℕ) (hlen : w.length ≤ 146)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  CycleHeightGap.root_length_le_146_of_low lowConverges w hlen hpos hd hi

theorem root_eq_one_of_multiplier_gap (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hgap : (3 * 4096 + 1 : ℕ) ^ w.length < 4096 ^ w.length * 2 ^ w.sum) :
    cycleRoot w = 1 :=
  PeriodicStateConvergence.cycleRoot_eq_one_of_reachesOne_cycleValue hpos hd hi
    (CycleHeightGap.cycleValue_reachesOne_of_gap lowConverges w hpos hd hi hgap)

theorem nontrivial_multiplier_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    4096 ^ w.length * 2 ^ w.sum ≤ (3 * 4096 + 1 : ℕ) ^ w.length := by
  have hbad : ¬ReachesOne (cycleValue w) := by
    intro hreach
    exact hne (PeriodicStateConvergence.cycleRoot_eq_one_of_reachesOne_cycleValue
      hpos hd hi hreach)
  exact CycleHeightGap.closed_affine_multiplier_bound lowConverges
    (affineWord_of_integral_root hd hi) hpos (cycleValue_pos hd hi) hbad

theorem root_one_power_of_base_length_le_146 {w : List ℕ} (hw : w ≠ [])
    (r : ℕ) (hlen : w.length ≤ 146) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator (CycleWordPowers.wordPower w r))
    (hi : (cycleRoot (CycleWordPowers.wordPower w r)).den = 1) :
    cycleRoot (CycleWordPowers.wordPower w r) = 1 := by
  rw [CycleWordPowers.root_power_eq_base hw r hd hi]
  exact root_length_le_146 w hlen hpos
    (CycleWordPowers.denominator_pos_base hw r hd hi)
    (CycleWordPowers.integral_base hw r hd hi)

theorem integral_exclusion_of_length_ge_147
    (hlong : ∀ w : List ℕ, 147 ≤ w.length → (∀ a ∈ w, 0 < a) →
      w.length < w.sum → w.sum < 2 * w.length →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion :=
  CycleHeightGap.integral_exclusion_of_length_ge_147_of_low lowConverges hlong

theorem integral_exclusion_of_power_primitive_length_ge_147
    (hlong : ∀ w : List ℕ, 147 ≤ w.length → (∀ a ∈ w, 0 < a) →
      CycleWordPowers.PowerPrimitive w → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w →
      (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply CycleWordPowers.integral_exclusion_of_power_primitive
  intro w _ hpos hprim hd hi
  by_cases hshort : w.length ≤ 146
  · exact root_length_le_146 w hshort hpos hd hi
  · by_contra hroot
    obtain ⟨hlo, hhi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
    exact hroot (hlong w (by omega) hpos hprim hlo hhi hd hi)

#print axioms lowConverges
#print axioms cycleValue_reachesOne_length_le_146
#print axioms root_length_le_146
#print axioms root_eq_one_of_multiplier_gap
#print axioms nontrivial_multiplier_bound
#print axioms root_one_power_of_base_length_le_146
#print axioms integral_exclusion_of_length_ge_147
#print axioms integral_exclusion_of_power_primitive_length_ge_147

end CollatzConjecture.CyclesThrough146
