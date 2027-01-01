import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319AncestorBridge
import Collatz.Community.Ledger.F319PartialBridge
import Collatz.Community.Ledger.F319GminAttained

/-!
[lean-h] Stage8: cash packaging -
a feasible word for even cell d has evens >= gmin(d)
AND its P-value is pinned 2^d*P = 68*2^(length) in
ZMod 243 (and partial analogue mod 3^(c+1), c<4).
Ancestor representation remains caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashPackage

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319AncestorBridge
open CollatzConjecture.F319PartialBridge
open CollatzConjecture.F319GminAttained

theorem cash_d0 {W : List Bool}
    (hW : FeasibleWordC (zcellC 0) (targetC 0) W) :
    4 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 0 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d0.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d2 {W : List Bool}
    (hW : FeasibleWordC (zcellC 2) (targetC 2) W) :
    7 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 2 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d2.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d4 {W : List Bool}
    (hW : FeasibleWordC (zcellC 4) (targetC 4) W) :
    5 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 4 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d4.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d6 {W : List Bool}
    (hW : FeasibleWordC (zcellC 6) (targetC 6) W) :
    2 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 6 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d6.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d8 {W : List Bool}
    (hW : FeasibleWordC (zcellC 8) (targetC 8) W) :
    9 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 8 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d8.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d10 {W : List Bool}
    (hW : FeasibleWordC (zcellC 10) (targetC 10) W) :
    4 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 10 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d10.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d12 {W : List Bool}
    (hW : FeasibleWordC (zcellC 12) (targetC 12) W) :
    4 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 12 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d12.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d14 {W : List Bool}
    (hW : FeasibleWordC (zcellC 14) (targetC 14) W) :
    7 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 14 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d14.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d16 {W : List Bool}
    (hW : FeasibleWordC (zcellC 16) (targetC 16) W) :
    5 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 16 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d16.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d18 {W : List Bool}
    (hW : FeasibleWordC (zcellC 18) (targetC 18) W) :
    3 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 18 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d18.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_d20 {W : List Bool}
    (hW : FeasibleWordC (zcellC 20) (targetC 20) W) :
    4 ≤ evens W
      ∧ (2 : ZMod (3 ^ 5)) ^ 20 * (pval W : ZMod (3 ^ 5))
        = 68 * (2 : ZMod (3 ^ 5)) ^ W.length :=
  ⟨gmin_min_d20.2 W hW, two_pow_mul_pval_of_feasible hW⟩

theorem cash_partial {d c : ℕ} (hc : c < 4)
    {W : List Bool}
    (hW : FeasibleWordC (zcellC d) (targetC d) W) :
    (2 : ZMod (3 ^ (c + 1))) ^ d
        * (pvalLe c W : ZMod (3 ^ (c + 1)))
      = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length :=
  two_pow_mul_pvalLe_of_feasible hc hW

theorem cash_length_d0 {W : List Bool}
    (hW : FeasibleWordC (zcellC 0) (targetC 0) W) :
    4 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d0 hW).1
  omega

theorem cash_length_d2 {W : List Bool}
    (hW : FeasibleWordC (zcellC 2) (targetC 2) W) :
    7 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d2 hW).1
  omega

theorem cash_length_d4 {W : List Bool}
    (hW : FeasibleWordC (zcellC 4) (targetC 4) W) :
    5 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d4 hW).1
  omega

theorem cash_length_d6 {W : List Bool}
    (hW : FeasibleWordC (zcellC 6) (targetC 6) W) :
    2 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d6 hW).1
  omega

theorem cash_length_d8 {W : List Bool}
    (hW : FeasibleWordC (zcellC 8) (targetC 8) W) :
    9 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d8 hW).1
  omega

theorem cash_length_d10 {W : List Bool}
    (hW : FeasibleWordC (zcellC 10) (targetC 10) W) :
    4 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d10 hW).1
  omega

theorem cash_length_d12 {W : List Bool}
    (hW : FeasibleWordC (zcellC 12) (targetC 12) W) :
    4 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d12 hW).1
  omega

theorem cash_length_d14 {W : List Bool}
    (hW : FeasibleWordC (zcellC 14) (targetC 14) W) :
    7 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d14 hW).1
  omega

theorem cash_length_d16 {W : List Bool}
    (hW : FeasibleWordC (zcellC 16) (targetC 16) W) :
    5 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d16 hW).1
  omega

theorem cash_length_d18 {W : List Bool}
    (hW : FeasibleWordC (zcellC 18) (targetC 18) W) :
    3 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d18 hW).1
  omega

theorem cash_length_d20 {W : List Bool}
    (hW : FeasibleWordC (zcellC 20) (targetC 20) W) :
    4 ≤ W.length := by
  have h := odds_add_evens W
  have hg := (cash_d20 hW).1
  omega

end CollatzConjecture.F319CashPackage
