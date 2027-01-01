import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319AncestorBridge
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashPackage
import Collatz.Community.Ledger.F319BoundedAncestor

/-!
[lean-h] Stage20 draft, DO NOT SUBMIT until stage19 lands
and its follow-up is taken; proof untested locally.
Per even cell d: gmin evens bound plus bounded-representative
intermediate ancestor equation at an odds-5 prefix.
Actual ancestor representation and cash/padding remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashAncestor

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319AncestorBridge
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashPackage
open CollatzConjecture.F319BoundedAncestor

theorem cash_ancestor_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    4 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 0
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d0 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    7 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 2
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d2 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    5 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 4
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d4 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    2 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 6
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d6 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 8
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d8 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    4 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 10
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d10 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    4 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 12
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d12 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    7 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 14
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d14 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    5 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 16
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d16 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    3 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 18
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d18 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

theorem cash_ancestor_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    4 ≤ evens (U ++ V)
      ∧ ∃ (r : ℕ) (x q : ℤ),
          r < 243
          ∧ (r : ZMod (3 ^ 5)) = zcellC 20
          ∧ (2 ^ U.length * r : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q :=
  ⟨(cash_d20 hW).1,
    exists_bounded_ancestor_odds5 hU hW hodds⟩

end CollatzConjecture.F319CashAncestor
