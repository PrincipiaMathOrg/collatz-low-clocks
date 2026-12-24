import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319PartialBridge
import Collatz.Community.Ledger.F319CashPackage

/-!
[lean-h] Stage9 draft (DO NOT SUBMIT until CashPackage lands
and ancestor-remainder follow-up is taken): partial cash -
feasible word even d: evens>=gmin(d), full P pin mod243,
partial P_le(c) pin mod 3^(c+1) for c<4.
Ancestor representation caller obligation; Step-on-S/Gamma
NOT established.
-/

namespace CollatzConjecture.F319CashPartial

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319PartialBridge
open CollatzConjecture.F319CashPackage

theorem cash_partial_d0 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 0) (targetC 0) W) :
    4 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 0 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 0
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d0 hW).1, (cash_d0 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d2 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 2) (targetC 2) W) :
    7 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 2 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 2
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d2 hW).1, (cash_d2 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d4 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 4) (targetC 4) W) :
    5 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 4 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 4
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d4 hW).1, (cash_d4 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d6 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 6) (targetC 6) W) :
    2 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 6 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 6
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d6 hW).1, (cash_d6 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d8 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 8) (targetC 8) W) :
    9 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 8 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 8
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d8 hW).1, (cash_d8 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d10 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 10) (targetC 10) W) :
    4 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 10 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 10
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d10 hW).1, (cash_d10 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d12 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 12) (targetC 12) W) :
    4 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 12 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 12
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d12 hW).1, (cash_d12 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d14 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 14) (targetC 14) W) :
    7 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 14 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 14
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d14 hW).1, (cash_d14 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d16 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 16) (targetC 16) W) :
    5 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 16 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 16
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d16 hW).1, (cash_d16 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d18 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 18) (targetC 18) W) :
    3 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 18 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 18
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d18 hW).1, (cash_d18 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

theorem cash_partial_d20 {c : ℕ} (hc : c < 4) {W : List Bool}
    (hW : FeasibleWordC (zcellC 20) (targetC 20) W) :
    4 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 20 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length
      ∧ (2 : ZMod (3 ^ (c + 1))) ^ 20
          * (pvalLe c W : ZMod (3 ^ (c + 1)))
        = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  ⟨(cash_d20 hW).1, (cash_d20 hW).2,
    two_pow_mul_pvalLe_of_feasible hc hW⟩

end CollatzConjecture.F319CashPartial
