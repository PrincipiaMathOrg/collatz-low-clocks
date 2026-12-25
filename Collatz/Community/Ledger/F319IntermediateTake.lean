import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319FeasibleAssembly
import Collatz.Community.Ledger.F319FinalCongruence
import Collatz.Community.Ledger.F319PrefixCongruence
import Collatz.Community.Ledger.F319IntermediateValue

/-!
[lean-h] Stage17 draft, DO NOT SUBMIT until stage16 lands
and its follow-up is taken; proof untested locally.
Take-prefix form of the intermediate ancestor value, and
the feasible-word form at odds <= 5.  Actual ancestor
representation and cash/padding remain caller obligations;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319IntermediateTake

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319FeasibleAssembly
open CollatzConjecture.F319FinalCongruence
open CollatzConjecture.F319IntermediateValue

theorem exists_intermediate_take
    {zcell : ZMod (3 ^ 5)} {W : List Bool} (n : ℕ)
    (h : FinalCongruence zcell W) :
    ∃ (r : ℕ) (x q : ℤ),
      (r : ZMod (3 ^ 5)) = zcell
      ∧ (2 ^ (W.take n).length * r : ℤ)
          = pval (W.take n) + 3 ^ odds (W.take n) * x
      ∧ (pvalFrom (odds (W.take n)) (W.drop n) : ℤ)
          = 3 ^ odds (W.take n) * q
      ∧ (q : ZMod (3 ^ odds (W.drop n)))
          = 2 ^ (W.drop n).length
            * (x : ZMod (3 ^ odds (W.drop n))) :=
  exists_intermediate_value (U := W.take n) (V := W.drop n)
    (by rw [List.take_append_drop]; exact h)

theorem exists_intermediate_take_of_feasible
    {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {W : List Bool} (n : ℕ)
    (hfeas : FeasibleWordC zcell target W)
    (hodds : odds W ≤ 5) :
    ∃ (r : ℕ) (x q : ℤ),
      (r : ZMod (3 ^ 5)) = zcell
      ∧ (2 ^ (W.take n).length * r : ℤ)
          = pval (W.take n) + 3 ^ odds (W.take n) * x
      ∧ (pvalFrom (odds (W.take n)) (W.drop n) : ℤ)
          = 3 ^ odds (W.take n) * q
      ∧ (q : ZMod (3 ^ odds (W.drop n)))
          = 2 ^ (W.drop n).length
            * (x : ZMod (3 ^ odds (W.drop n))) :=
  exists_intermediate_take n
    (finalCongruence_of_feasible hfeas hodds)

end CollatzConjecture.F319IntermediateTake
