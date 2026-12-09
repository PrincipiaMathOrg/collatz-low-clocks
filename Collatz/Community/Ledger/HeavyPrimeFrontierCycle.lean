import Collatz.Community.Ledger.ValleyFrontierCycle
import Collatz.Community.Ledger.TwentyOneHeavyMinima
import Collatz.Community.Ledger.NewPrimePeriodExclusions

/-!
# The residual class of cycle words with the heavy-count and prime-period gates

`ValleyFrontierCycle.ValleyFrontier` collects the landed gates on a reduced
counterexample word. Two later gates are folded in here:
* `HeavyAlternative.twenty_one_le_heavy`: at least 21 exponents are ≥ 2;
* `NewPrimePeriodExclusions.million_counterexample_length_not_mem`: the length
  is none of the twelve excluded prime periods.
`HeavyPrimeFrontier` is equivalent to `ValleyFrontier`, so the equivalence with
`NoNontrivialCycle` and the verbatim route target carry over. The reduction is
conditional: the hypothesis `H` is open, and nothing here proves the route
target.
-/

namespace CollatzConjecture.HeavyPrimeFrontierCycle

open CycleCounterexampleReduction ValleyFrontierCycle

/-- The residual class with the heavy-count and prime-period gates added. -/
structure HeavyPrimeFrontier (w : List ℕ) : Prop
    extends ValleyFrontier w where
  heavy_ge : 21 ≤ w.countP (fun a => decide (2 ≤ a))
  length_not_mem : w.length ∉ NewPrimePeriodExclusions.periods

/-- Every word of the valley frontier already passes the two new gates. -/
theorem heavyPrimeFrontier_of_valleyFrontier (w : List ℕ) (hv : ValleyFrontier w) :
    HeavyPrimeFrontier w where
  toValleyFrontier := hv
  heavy_ge :=
    HeavyAlternative.twenty_one_le_heavy w hv.exponents_pos hv.denominator_pos
      hv.integral hv.nontrivial
  length_not_mem :=
    NewPrimePeriodExclusions.million_counterexample_length_not_mem w
      hv.toMillionCounterexample

theorem heavyPrimeFrontier_iff_valleyFrontier (w : List ℕ) :
    HeavyPrimeFrontier w ↔ ValleyFrontier w :=
  ⟨fun h => h.toValleyFrontier, heavyPrimeFrontier_of_valleyFrontier w⟩

theorem heavyPrimeFrontier_of_counterexample (w : List ℕ) (hw : Counterexample w) :
    HeavyPrimeFrontier w :=
  heavyPrimeFrontier_of_valleyFrontier w (valleyFrontier_of_counterexample w hw)

theorem noNontrivialCycle_iff_no_heavyPrimeFrontier :
    NoNontrivialCycle ↔ ¬∃ w : List ℕ, HeavyPrimeFrontier w := by
  rw [noNontrivialCycle_iff_no_valleyFrontier]
  constructor
  · rintro hn ⟨w, hw⟩
    exact hn ⟨w, hw.toValleyFrontier⟩
  · rintro hn ⟨w, hw⟩
    exact hn ⟨w, heavyPrimeFrontier_of_valleyFrontier w hw⟩

/-- The route target of `Collatz/Routes/CycleArithmetic.lean`, with its
hypotheses verbatim, from the refutation of the new residual class alone.
This is a conditional reduction: the hypothesis `H` is open. -/
theorem cycleRoot_eq_one_of_integral_long_word_of_heavyPrimeFrontier
    (H : ∀ u : List ℕ, HeavyPrimeFrontier u → False)
    (w : List ℕ) (hlen : 5 ≤ w.length) (hwpos : ∀ a ∈ w, 0 < a)
    (hslo : w.length < w.sum) (hshi : w.sum < 2 * w.length)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) :
    cycleRoot w = 1 :=
  cycleRoot_eq_one_of_integral_long_word_of_valleyFrontier
    (fun u hu => H u (heavyPrimeFrontier_of_valleyFrontier u hu))
    w hlen hwpos hslo hshi hd hden

/-- The same hypothesis closes the project's cycle obligation. -/
theorem noNontrivialCycle_of_no_heavyPrimeFrontier
    (H : ∀ u : List ℕ, HeavyPrimeFrontier u → False) : NoNontrivialCycle :=
  noNontrivialCycle_iff_no_heavyPrimeFrontier.mpr (fun ⟨u, hu⟩ => H u hu)

end CollatzConjecture.HeavyPrimeFrontierCycle
