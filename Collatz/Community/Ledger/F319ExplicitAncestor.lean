import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashAncestor

/-!
[lean-h] Stage21: explicit bounded representative.
Per even cell d=0..20 the bounded ancestor representative
r<243 with cast zcellC d is uniquely the explicit numeral
R_d = 68*122^d mod 243; hence the cash-ancestor package
holds with r replaced by R_d. Actual ancestor represented
by a feasible word and cash/padding conclusion remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319ExplicitAncestor

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashAncestor

theorem eq_of_lt_cast_eq {r R : ℕ} (hr : r < 243)
    (hR : R < 243)
    (h : (r : ZMod (3 ^ 5)) = (R : ZMod (3 ^ 5))) :
    r = R := by
  have hmod : r % (3 ^ 5) = R % (3 ^ 5) :=
    (ZMod.natCast_eq_natCast_iff r R (3 ^ 5)).mp h
  have hr' : r < 3 ^ 5 := hr
  have hR' : R < 3 ^ 5 := hR
  rwa [Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hR'] at hmod

theorem cash_explicit_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    4 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 68 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d0 hU hW hodds
  have hr : r = 68 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    7 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 17 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d2 hU hW hodds
  have hr : r = 17 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    5 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 65 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d4 hU hW hodds
  have hr : r = 65 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    2 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 77 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d6 hU hW hodds
  have hr : r = 77 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 80 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d8 hU hW hodds
  have hr : r = 80 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    4 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 20 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d10 hU hW hodds
  have hr : r = 20 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    4 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 5 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d12 hU hW hodds
  have hr : r = 5 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    7 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 62 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d14 hU hW hodds
  have hr : r = 62 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    5 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 137 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d16 hU hW hodds
  have hr : r = 137 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    3 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 95 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d18 hU hW hodds
  have hr : r = 95 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

theorem cash_explicit_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    4 ≤ evens (U ++ V)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 206 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, r, x, q, hrlt, hrcast, hx, hq⟩ :=
    cash_ancestor_d20 hU hW hodds
  have hr : r = 206 := by
    apply eq_of_lt_cast_eq hrlt (by norm_num)
    rw [hrcast, zcellC_eq_cast]
    decide
  subst hr
  exact ⟨hev, x, q, hx, hq⟩

end CollatzConjecture.F319ExplicitAncestor
