import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319SuffixEven

/-!
[lean-h] Stage23: suffix pval identity.
All-even suffix V: pvalFrom 5 V + 243 = 243 * 2^V.length,
so the q in the ancestor equation is explicit.
Actual ancestor representation and cash/padding remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319SuffixPval

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319SuffixEven

theorem pvalFrom_five_all_false {V : List Bool}
    (hV : ∀ b ∈ V, b = false) :
    pvalFrom 5 V + 243 = 243 * 2 ^ V.length := by
  induction V with
  | nil => norm_num [pvalFrom]
  | cons a V ih =>
    have ha : a = false := hV a (by simp)
    subst ha
    have ih' := ih (fun b hb => hV b (by simp [hb]))
    simp only [pvalFrom, List.length_cons]
    have h3 : (3 : ℕ) ^ 5 = 243 := by norm_num
    rw [h3]
    have hpow : (2 : ℕ) ^ (V.length + 1)
        = 2 ^ V.length + 2 ^ V.length := by
      rw [pow_succ]; ring
    rw [hpow]
    omega

theorem suffix_pval_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 68 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d0 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    12 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 17 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d2 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    10 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 65 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d4 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    7 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 77 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d6 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    14 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 80 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d8 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 20 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d10 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 5 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d12 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    12 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 62 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d14 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    10 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 137 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d16 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    8 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 95 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d18 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

theorem suffix_pval_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ pvalFrom 5 V + 243 = 243 * 2 ^ V.length
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 206 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, -, hall, x, -, hx, -⟩ :=
    suffix_even_d20 hU hW hodds
  exact ⟨hlen, pvalFrom_five_all_false hall, x, hx⟩

end CollatzConjecture.F319SuffixPval
