import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319SuffixEven
import Collatz.Community.Ledger.F319SuffixQ

/-!
[lean-h] Stage25: full-word cash equation.
Full-word cash equation at odds-5 prefix:
2^(U++V).length * R_d = pval (U++V) + 243 * y.
Actual ancestor representation and padding conclusion
remain caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319FullCash

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319SuffixEven
open CollatzConjecture.F319SuffixQ

theorem full_cash_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 68 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d0 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    12 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 17 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d2 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    10 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 65 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d4 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    7 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 77 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d6 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    14 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 80 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d8 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 20 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d10 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 5 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d12 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    12 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 62 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d14 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    10 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 137 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d16 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    8 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 95 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d18 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

theorem full_cash_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ ∃ (y : ℤ),
          (2 ^ (U ++ V).length * 206 : ℤ)
            = pval (U ++ V) + 243 * y := by
  obtain ⟨hlen, hq, x, hx⟩ := suffix_q_d20 hU hW hodds
  have hp : pval (U ++ V)
      = 2 ^ V.length * pval U + pvalFrom 5 V := by
    unfold pval
    rw [pvalFrom_append, hU]
  refine ⟨hlen, 2 ^ V.length * x - 2 ^ V.length + 1, ?_⟩
  have hlen2 : (U ++ V).length = U.length + V.length :=
    List.length_append
  have hp' : (pval (U ++ V) : ℤ)
      = 2 ^ V.length * pval U + 243 * (2 ^ V.length - 1 : ℤ) := by
    rw [hp]; push_cast; linarith [hq]
  rw [hlen2, pow_add]
  push_cast
  nlinarith [hx, hp']

end CollatzConjecture.F319FullCash
