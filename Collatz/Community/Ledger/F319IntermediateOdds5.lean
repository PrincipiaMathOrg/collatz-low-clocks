import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319FeasibleAssembly
import Collatz.Community.Ledger.F319FinalCongruence
import Collatz.Community.Ledger.F319IntermediateValue

/-!
[lean-h] Stage18: odds-5 prefix specialization of the
same-witness intermediate ancestor value, plus feasible-word
form.  Actual ancestor representation and cash/padding remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319IntermediateOdds5

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319FeasibleAssembly
open CollatzConjecture.F319FinalCongruence
open CollatzConjecture.F319IntermediateValue

theorem exists_intermediate_odds5
    {zcell : ZMod (3 ^ 5)} {U V : List Bool}
    (hU : odds U = 5)
    (h : FinalCongruence zcell (U ++ V)) :
    ∃ (r : ℕ) (x q : ℤ),
      (r : ZMod (3 ^ 5)) = zcell
      ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
      ∧ (pvalFrom 5 V : ℤ) = 243 * q
      ∧ (q : ZMod (3 ^ odds V))
          = 2 ^ V.length * (x : ZMod (3 ^ odds V)) := by
  obtain ⟨r, x, q, hr, hx, hq, hcong⟩ :=
    exists_intermediate_value h
  refine ⟨r, x, q, hr, ?_, ?_, hcong⟩
  · rw [hU] at hx
    norm_num at hx
    exact hx
  · rw [hU] at hq
    norm_num at hq
    exact hq

theorem exists_intermediate_odds5_of_feasible
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {U V : List Bool}
    (hU : odds U = 5)
    (hfeas : FeasibleWordC zcell target (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ (r : ℕ) (x q : ℤ),
      (r : ZMod (3 ^ 5)) = zcell
      ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
      ∧ (pvalFrom 5 V : ℤ) = 243 * q
      ∧ (q : ZMod (3 ^ odds V))
          = 2 ^ V.length * (x : ZMod (3 ^ odds V)) :=
  exists_intermediate_odds5 hU
    (finalCongruence_of_feasible hfeas hodds)

end CollatzConjecture.F319IntermediateOdds5
