import Collatz.Community.Ledger.IntegralCycleObstructions

/-!
# The residual class of cycle words left by the landed gates

`Collatz/Routes/CycleArithmetic.lean` still carries one `sorry`:
`cycleRoot_eq_one_of_integral_long_word`, the arithmetic exclusion for
integral-root words of at least five odd steps in the division range.

This file collects what is already landed about such a word into ONE
predicate, `ValleyFrontier`, and proves the route target verbatim from the
refutation of that predicate alone. The reduction is honest and conditional:
the hypothesis `H` is open research, and nothing here claims the unconditional
route target.

The new tier sits above `CycleFrontierMillion.MillionCounterexample` and adds
the successor-packing frontier (`SuccessorPacking`: length at least 3631,
at least 1507 exponents equal to one, the successor multiplier and slope
bounds), the valley lower bounds (`FewValleyNumeric.nine_le_valleys`,
`ValleyAnalytic.valley_count_ge_375`) and both rotation mismatch exclusions
(`MerleArc.mismatch_count_ne_two`, `ThreeGapActual.exclude_three_mismatches`).
No new mathematical assumption is used: every field is an application of a
landed theorem to the four standard hypotheses of a counterexample word.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.ValleyFrontierCycle

open CycleCounterexampleReduction

/-- The residual class of cycle words left by the landed gates: a reduced
counterexample that in addition carries the successor-packing frontier
(length at least 3631, at least 1507 exponents equal to one), the valley
lower bounds and both rotation mismatch exclusions. Refuting this one
predicate is exactly what remains of the cycle route. -/
structure ValleyFrontier (w : List ℕ) : Prop
    extends CycleFrontierMillion.MillionCounterexample w where
  length_ge_3631 : 3631 ≤ w.length
  successor_bound : (1000000 : ℕ) ^ w.length * 2 ^ (2 * w.sum) ≤ 9000005 ^ w.length
  sum_ratio_successor : 2966 * w.sum < 4701 * w.length
  one_density_successor : 1231 * w.length < 2966 * w.count 1
  count_one_ge_1507 : 1507 ≤ w.count 1
  valleys_ge_nine : 9 ≤ ValleyBlocks.valleyCount w
  valleys_ge_375_of_long : 2 ^ 334 ≤ w.length → 375 ≤ ValleyBlocks.valleyCount w
  mismatch_ne_two : ∀ i j : ℕ, (TwoMismatchArc.mismatches w i j).card ≠ 2
  mismatch_ne_three : ∀ i j : ℕ, (TwoMismatchArc.mismatches w i j).card ≠ 3

/-- Every reduced counterexample already satisfies the whole residual list. -/
theorem valleyFrontier_of_counterexample (w : List ℕ) (hw : Counterexample w) :
    ValleyFrontier w where
  toMillionCounterexample := CycleFrontierMillion.million_of_counterexample w hw
  length_ge_3631 :=
    SuccessorPacking.nontrivial_length_ge_3631 w hw.exponents_pos hw.denominator_pos
      hw.integral hw.nontrivial
  successor_bound :=
    SuccessorPacking.nontrivial_successor_bound w hw.exponents_pos hw.denominator_pos
      hw.integral hw.nontrivial
  sum_ratio_successor :=
    SuccessorPacking.nontrivial_sum_ratio w hw.exponents_pos hw.denominator_pos
      hw.integral hw.nontrivial
  one_density_successor :=
    SuccessorPacking.nontrivial_one_density w hw.exponents_pos hw.denominator_pos
      hw.integral hw.nontrivial
  count_one_ge_1507 :=
    SuccessorPacking.nontrivial_count_one_ge_1507 w hw.exponents_pos hw.denominator_pos
      hw.integral hw.nontrivial
  valleys_ge_nine :=
    FewValleyNumeric.nine_le_valleys w hw.exponents_pos hw.denominator_pos
      hw.integral hw.nontrivial
  valleys_ge_375_of_long := fun hk =>
    ValleyAnalytic.valley_count_ge_375 w hw.exponents_pos hw.denominator_pos
      hw.integral hw.nontrivial hk
  mismatch_ne_two := fun i j =>
    MerleArc.mismatch_count_ne_two i j hw.exponents_pos hw.denominator_pos hw.integral
  mismatch_ne_three := fun i j =>
    ThreeGapActual.exclude_three_mismatches w i j hw.exponents_pos hw.denominator_pos
      hw.integral hw.nontrivial

/-- Nothing is lost by passing to the residual class. -/
theorem counterexample_of_valleyFrontier (w : List ℕ) (hv : ValleyFrontier w) :
    Counterexample w :=
  counterexample_of_primitive w hv.exponents_pos hv.primitive hv.denominator_pos
    hv.integral hv.nontrivial

theorem exists_valleyFrontier (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    ∃ u : List ℕ, u.length ≤ w.length ∧ cycleRoot u = cycleRoot w ∧ ValleyFrontier u := by
  obtain ⟨u, hul, hur, hu⟩ := exists_reduced_counterexample w hpos hd hi hne
  exact ⟨u, hul, hur, valleyFrontier_of_counterexample u hu⟩

theorem noNontrivialCycle_iff_no_valleyFrontier :
    NoNontrivialCycle ↔ ¬∃ w : List ℕ, ValleyFrontier w := by
  constructor
  · intro hc ⟨w, hw⟩
    exact (noNontrivialCycle_iff_no_reduced_counterexample.mp hc)
      ⟨w, counterexample_of_valleyFrontier w hw⟩
  · intro hn
    apply noNontrivialCycle_iff_no_reduced_counterexample.mpr
    rintro ⟨w, hw⟩
    exact hn ⟨w, valleyFrontier_of_counterexample w hw⟩

/-- The route target of `Collatz/Routes/CycleArithmetic.lean`, with its
hypotheses verbatim, follows from the refutation of the residual class alone.
This is a conditional reduction: the hypothesis `H` is open. -/
theorem cycleRoot_eq_one_of_integral_long_word_of_valleyFrontier
    (H : ∀ u : List ℕ, ValleyFrontier u → False)
    (w : List ℕ) (hlen : 5 ≤ w.length) (hwpos : ∀ a ∈ w, 0 < a)
    (hslo : w.length < w.sum) (hshi : w.sum < 2 * w.length)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) :
    cycleRoot w = 1 := by
  by_contra hne
  obtain ⟨u, _, _, hu⟩ := exists_valleyFrontier w hwpos hd hden hne
  exact H u hu

/-- The same hypothesis closes the project's cycle obligation. -/
theorem noNontrivialCycle_of_no_valleyFrontier
    (H : ∀ u : List ℕ, ValleyFrontier u → False) : NoNontrivialCycle :=
  noNontrivialCycle_iff_no_valleyFrontier.mpr (fun ⟨u, hu⟩ => H u hu)

#print axioms valleyFrontier_of_counterexample
#print axioms counterexample_of_valleyFrontier
#print axioms exists_valleyFrontier
#print axioms noNontrivialCycle_iff_no_valleyFrontier
#print axioms cycleRoot_eq_one_of_integral_long_word_of_valleyFrontier
#print axioms noNontrivialCycle_of_no_valleyFrontier

end CollatzConjecture.ValleyFrontierCycle
