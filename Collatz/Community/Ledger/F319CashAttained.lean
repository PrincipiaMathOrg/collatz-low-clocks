import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319AncestorBridge
import Collatz.Community.Ledger.F319GminAttained
import Collatz.Community.Ledger.F319CashPackage

/-!
[lean-h] Stage10 draft (DO NOT SUBMIT until CashPackage lands
and a follow-up is taken): gmin is attained by a feasible
word whose P-value is pinned, even d=0..20.
Ancestor representation caller obligation; Step-on-S/Gamma
NOT established.
-/

namespace CollatzConjecture.F319CashAttained

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319AncestorBridge
open CollatzConjecture.F319GminAttained

theorem cash_attained_d0 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 0) (targetC 0) W
        ∧ evens W = 4
        ∧ (2 : ZMod (3 ^ 5)) ^ 0 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d0
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d2 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 2) (targetC 2) W
        ∧ evens W = 7
        ∧ (2 : ZMod (3 ^ 5)) ^ 2 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d2
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d4 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 4) (targetC 4) W
        ∧ evens W = 5
        ∧ (2 : ZMod (3 ^ 5)) ^ 4 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d4
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d6 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 6) (targetC 6) W
        ∧ evens W = 2
        ∧ (2 : ZMod (3 ^ 5)) ^ 6 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d6
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d8 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 8) (targetC 8) W
        ∧ evens W = 9
        ∧ (2 : ZMod (3 ^ 5)) ^ 8 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d8
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d10 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 10) (targetC 10) W
        ∧ evens W = 4
        ∧ (2 : ZMod (3 ^ 5)) ^ 10 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d10
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d12 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 12) (targetC 12) W
        ∧ evens W = 4
        ∧ (2 : ZMod (3 ^ 5)) ^ 12 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d12
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d14 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 14) (targetC 14) W
        ∧ evens W = 7
        ∧ (2 : ZMod (3 ^ 5)) ^ 14 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d14
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d16 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 16) (targetC 16) W
        ∧ evens W = 5
        ∧ (2 : ZMod (3 ^ 5)) ^ 16 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d16
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d18 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 18) (targetC 18) W
        ∧ evens W = 3
        ∧ (2 : ZMod (3 ^ 5)) ^ 18 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d18
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

theorem cash_attained_d20 :
    ∃ W : List Bool,
      FeasibleWordC (zcellC 20) (targetC 20) W
        ∧ evens W = 4
        ∧ (2 : ZMod (3 ^ 5)) ^ 20 * (pval W : ZMod (3 ^ 5))
          = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  obtain ⟨W, hW, hev⟩ := gmin_attained_d20
  exact ⟨W, hW, hev, two_pow_mul_pval_of_feasible hW⟩

end CollatzConjecture.F319CashAttained
