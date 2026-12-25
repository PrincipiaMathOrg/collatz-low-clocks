import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319SuffixQ
import Collatz.Community.Ledger.F319CashPadQ

/-!
[lean-h] Stage33 draft, DO NOT SUBMIT until stage32 lands
and its follow-up is taken; proof untested locally.
CashPadQ joined with exact total length
(U ++ V).length = evens U + V.length + 5 and its cell bound.
Actual ancestor representation and cash/padding conclusion
remain caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashPadLen

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319SuffixQ
open CollatzConjecture.F319CashPadQ

theorem cash_pad_len_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 68 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d0 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d0 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d0 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 17 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d2 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d2 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d2 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 65 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d4 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d4 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d4 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 7 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 77 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d6 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d6 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d6 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 14 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 80 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d8 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d8 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d8 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 20 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d10 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d10 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d10 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 5 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d12 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d12 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d12 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 62 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d14 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d14 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d14 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 137 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d16 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d16 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d16 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 8 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 95 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d18 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d18 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d18 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

theorem cash_pad_len_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 206 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, hq, x, hx⟩ :=
    cash_pad_q_d20 hU hW hodds
  obtain ⟨hlb, -, -, -⟩ := suffix_q_d20 hU hW hodds
  have hlen : (U ++ V).length
      = evens U + V.length + 5 := by
    have h1 := odds_add_evens (U ++ V)
    have h2 : odds (U ++ V) = 5 := by
      rw [odds_append, hU] at hodds ⊢
      omega
    have h3 : evens (U ++ V) = evens U + V.length := by
      obtain ⟨hsplit, -, -, -⟩ :=
        cash_pad_q_d20 hU hW hodds
      exact hsplit
    omega
  exact ⟨hlen, hlb, hq, x, hx⟩

end CollatzConjecture.F319CashPadLen
