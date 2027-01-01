import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319SuffixPval

/-!
[lean-h] Stage24: explicit suffix q.
Explicit q = 2^V.length - 1 in pvalFrom 5 V = 243*q,
packaged with length bound and ancestor equation.
Actual ancestor representation and cash/padding remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319SuffixQ

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319SuffixPval

theorem suffix_q_eq {V : List Bool}
    (hV : ∀ b ∈ V, b = false) :
    (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ) := by
  have h := pvalFrom_five_all_false hV
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h'
  linarith

theorem suffix_q_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 68 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d0 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 17 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d2 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 65 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d4 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    7 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 77 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d6 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    14 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 80 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d8 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 20 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d10 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 5 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d12 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 62 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d14 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 137 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d16 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    8 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 95 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d18 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

theorem suffix_q_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 206 : ℤ) = pval U + 243 * x := by
  obtain ⟨hlen, hp, x, hx⟩ := suffix_pval_d20 hU hW hodds
  have h' : ((pvalFrom 5 V + 243 : ℕ) : ℤ)
      = ((243 * 2 ^ V.length : ℕ) : ℤ) := by exact_mod_cast hp
  push_cast at h'
  exact ⟨hlen, by linarith, x, hx⟩

end CollatzConjecture.F319SuffixQ
