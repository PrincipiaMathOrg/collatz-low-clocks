import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319AncestorBridge
import Collatz.Community.Ledger.F319FinalCongruence
import Collatz.Community.Ledger.F319FinalCongruence2
import Collatz.Community.Ledger.F319FinalCongruence3

/-!
[lean-h] Stage14 draft (DO NOT SUBMIT until stage13 lands
and its follow-up is taken): assemble FeasibleWordC from
FinalCongruence at odds >= 5 (residue component, stage13)
plus the partial-target hypotheses c < 4; and the converse
packaging feasible => FinalCongruence-truncation data.
Actual ancestor representation remains a caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319FeasibleAssembly

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319AncestorBridge
open CollatzConjecture.F319FinalCongruence
open CollatzConjecture.F319FinalCongruence2
open CollatzConjecture.F319FinalCongruence3

theorem feasible_of_finalCongruence_partial
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {W : List Bool}
    (hodds : 5 ≤ odds W)
    (hfc : FinalCongruence zcell W)
    (hpartial : ∀ c < 4,
      partialFrom c 0 0 W = target c) :
    FeasibleWordC zcell target W :=
  ⟨residue_of_finalCongruence_odds_ge_five hodds hfc,
    hpartial⟩

theorem feasible_iff_residue_partial
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {W : List Bool} :
    FeasibleWordC zcell target W
      ↔ residueFrom 0 0 W = zcell
        ∧ ∀ c < 4, partialFrom c 0 0 W = target c :=
  Iff.rfl

theorem finalCongruence_and_partial_of_feasible
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {W : List Bool}
    (hodds : odds W ≤ 5)
    (hfeas : FeasibleWordC zcell target W) :
    FinalCongruence zcell W
      ∧ ∀ c < 4, partialFrom c 0 0 W = target c :=
  ⟨finalCongruence_of_feasible hfeas hodds, hfeas.2⟩

end CollatzConjecture.F319FeasibleAssembly
