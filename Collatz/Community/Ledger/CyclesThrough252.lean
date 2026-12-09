import Collatz.Community.Ledger.CycleGapMonotonicity
import Collatz.Community.Ledger.FiniteConvergence12825
import Collatz.Community.Ledger.CycleWordPowers

/-!
# Integral cycle words through 252 odd steps

The old multiplier certificates are transported to the new cutoff; only the
53 new lengths 200 through 252 are recomputed. New even starts reuse the old
convergence range by the proved odd-only extension rule.
-/

set_option exponentiation.threshold 1024

namespace CollatzConjecture.CyclesThrough252

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem gap_tail_12825_200_252 :
    (List.range 53).all (fun j =>
      decide ((3 * 12825 + 1 : ℕ)^(200 + j) <
        12825^(200 + j) * 2^(CycleHeightGap.firstSum (200 + j)))) = true := by decide

theorem gapCheck_12825_252 : CycleHeightGap.gapCheck 12825 252 = true := by
  have hp : CycleHeightGap.gapCheck 12825 199 = true :=
    CycleGapMonotonicity.gapCheck_cutoff_mono (B := 6725) (C := 12825) (K := 199)
      (by decide) (by decide) CyclesThrough199.gapCheck_6725_199
  apply (CycleHeightGap.gapCheck_spec 12825 252).mpr
  intro k hk hK
  by_cases hshort : k ≤ 199
  · exact (CycleHeightGap.gapCheck_spec 12825 199).mp hp k hk hshort
  · have htail := (List.all_eq_true.mp gap_tail_12825_200_252)
      (k - 200) (List.mem_range.mpr (by omega))
    have he : 200 + (k - 200) = k := by omega
    simpa only [he, decide_eq_true_eq] using htail

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem gap_at_253_fails :
    ¬((3 * 12825 + 1 : ℕ)^253 <
      12825^253 * 2^(CycleHeightGap.firstSum 253)) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem gap_at_200_fails_12824 :
    ¬((3 * 12824 + 1 : ℕ)^200 <
      12824^200 * 2^(CycleHeightGap.firstSum 200)) := by decide

theorem gap_at_200_iff_cutoff (B : ℕ) (hB : 0 < B) :
    ((3 * B + 1)^200 < B^200 * 2^(CycleHeightGap.firstSum 200)) ↔ 12825 ≤ B := by
  apply CycleGapMonotonicity.gap_iff_of_adjacent_boundary (M := 12825) (by decide) hB
  · exact (CycleHeightGap.gapCheck_spec 12825 252).mp
      gapCheck_12825_252 200 (by decide) (by decide)
  · exact gap_at_200_fails_12824

theorem gapCheck_252_iff_cutoff (B : ℕ) (hB : 0 < B) :
    CycleHeightGap.gapCheck B 252 = true ↔ 12825 ≤ B := by
  constructor
  · intro hc
    apply (gap_at_200_iff_cutoff B hB).mp
    exact (CycleHeightGap.gapCheck_spec B 252).mp hc 200 (by decide) (by decide)
  · intro hbound
    exact CycleGapMonotonicity.gapCheck_cutoff_mono (B := 12825) (C := B) (K := 252)
      (by decide) hbound gapCheck_12825_252

theorem lowConverges : CycleHeightGap.LowConverges 12825 :=
  FiniteConvergence12825.reachesOne_le_12825

theorem cycleValue_reachesOne_length_le_252 (w : List ℕ)
    (hlen : w.length ≤ 252) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    ReachesOne (cycleValue w) :=
  CycleHeightGap.cycleValue_reachesOne_of_gapCheck lowConverges
    gapCheck_12825_252 w hlen hpos hd hi

theorem root_length_le_252 (w : List ℕ) (hlen : w.length ≤ 252)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  CycleHeightGap.root_eq_one_of_gapCheck lowConverges
    gapCheck_12825_252 w hlen hpos hd hi

theorem nontrivial_multiplier_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    12825 ^ w.length * 2 ^ w.sum ≤ (3 * 12825 + 1 : ℕ) ^ w.length := by
  have hbad : ¬ReachesOne (cycleValue w) := by
    intro hreach
    exact hne (PeriodicStateConvergence.cycleRoot_eq_one_of_reachesOne_cycleValue
      hpos hd hi hreach)
  exact CycleHeightGap.closed_affine_multiplier_bound lowConverges
    (affineWord_of_integral_root hd hi) hpos (cycleValue_pos hd hi) hbad

theorem root_one_power_of_base_length_le_252 {w : List ℕ} (hw : w ≠ [])
    (r : ℕ) (hlen : w.length ≤ 252) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator (CycleWordPowers.wordPower w r))
    (hi : (cycleRoot (CycleWordPowers.wordPower w r)).den = 1) :
    cycleRoot (CycleWordPowers.wordPower w r) = 1 := by
  rw [CycleWordPowers.root_power_eq_base hw r hd hi]
  exact root_length_le_252 w hlen hpos
    (CycleWordPowers.denominator_pos_base hw r hd hi)
    (CycleWordPowers.integral_base hw r hd hi)

theorem integral_exclusion_of_length_ge_253
    (hlong : ∀ w : List ℕ, 253 ≤ w.length → (∀ a ∈ w, 0 < a) →
      w.length < w.sum → w.sum < 2 * w.length →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  intro w _ hpos hd hi
  by_cases hshort : w.length ≤ 252
  · exact root_length_le_252 w hshort hpos hd hi
  · by_contra hroot
    obtain ⟨hlo, hhi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
    exact hroot (hlong w (by omega) hpos hlo hhi hd hi)

theorem integral_exclusion_of_power_primitive_length_ge_253
    (hlong : ∀ w : List ℕ, 253 ≤ w.length → (∀ a ∈ w, 0 < a) →
      CycleWordPowers.PowerPrimitive w → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w →
      (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply CycleWordPowers.integral_exclusion_of_power_primitive
  intro w _ hpos hprim hd hi
  by_cases hshort : w.length ≤ 252
  · exact root_length_le_252 w hshort hpos hd hi
  · by_contra hroot
    obtain ⟨hlo, hhi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
    exact hroot (hlong w (by omega) hpos hprim hlo hhi hd hi)


#print axioms gap_tail_12825_200_252
#print axioms gapCheck_12825_252
#print axioms gap_at_253_fails
#print axioms gap_at_200_fails_12824
#print axioms gap_at_200_iff_cutoff
#print axioms gapCheck_252_iff_cutoff
#print axioms lowConverges
#print axioms cycleValue_reachesOne_length_le_252
#print axioms root_length_le_252
#print axioms nontrivial_multiplier_bound
#print axioms root_one_power_of_base_length_le_252
#print axioms integral_exclusion_of_length_ge_253
#print axioms integral_exclusion_of_power_primitive_length_ge_253

end CollatzConjecture.CyclesThrough252
