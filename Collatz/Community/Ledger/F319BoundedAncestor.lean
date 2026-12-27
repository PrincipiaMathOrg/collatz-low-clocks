import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319IntermediateOdds5

/-!
[lean-h] Stage19 draft, DO NOT SUBMIT until stage18 lands
and its follow-up is taken; proof untested locally.
Bounded representative: at an odds-5 prefix of a feasible
word of total odds <= 5, the intermediate ancestor equation
holds with r < 243 (replace r by r % 243, absorb into x).
Actual ancestor representation and cash/padding remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319BoundedAncestor

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319IntermediateOdds5

theorem exists_bounded_ancestor_odds5
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {U V : List Bool}
    (hU : odds U = 5)
    (hfeas : FeasibleWordC zcell target (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ (r : ℕ) (x q : ℤ),
      r < 243
      ∧ (r : ZMod (3 ^ 5)) = zcell
      ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
      ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨r, x, q, hr, hx, hq, -⟩ :=
    exists_intermediate_odds5_of_feasible hU hfeas hodds
  refine ⟨r % 243, x - 2 ^ U.length * (r / 243 : ℕ), q,
    Nat.mod_lt _ (by norm_num), ?_, ?_, hq⟩
  · have hcast : ((r % 243 : ℕ) : ZMod (3 ^ 5))
        = (r : ZMod (3 ^ 5)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact Nat.mod_modEq r 243
    rw [hcast, hr]
  · have hdiv : r = 243 * (r / 243) + r % 243 :=
      (Nat.div_add_mod r 243).symm
    have hx' : (2 ^ U.length * (r % 243 : ℕ) : ℤ)
        = pval U + 243 * (x - 2 ^ U.length * (r / 243 : ℕ)) := by
      have h1 : (r : ℤ) = 243 * (r / 243 : ℕ) + (r % 243 : ℕ) := by
        exact_mod_cast hdiv
      linear_combination hx - (2 ^ U.length : ℤ) * h1
    exact hx'

end CollatzConjecture.F319BoundedAncestor
