import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashPadLen
import Collatz.Community.Ledger.F319CashLenExp

/-!
[lean-h] Stage35 (lean-85ce779f4f66).
Full per-cell cash package in one conjunction: exact total
length, cell length lower bound, suffix padding equation,
prefix ancestor equation, and cash congruence with exponent
exactly the total word length. Actual ancestor representation
and cash/padding conclusion remain caller obligations;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashFull

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashPadLen
open CollatzConjecture.F319CashLenExp

theorem cash_full_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 68 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 68 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d0 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d0 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 17 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 17 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d2 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d2 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 65 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 65 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d4 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d4 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 7 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 77 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 77 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d6 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d6 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 14 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 80 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 80 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d8 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d8 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 20 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 20 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d10 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d10 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 5 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 5 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d12 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d12 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 62 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 62 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d14 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d14 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 137 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 137 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d16 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d16 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 8 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 95 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 95 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d18 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d18 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

theorem cash_full_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 206 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 206 [ZMOD 243] := by
  obtain ⟨hlen, hlb, hq, hx⟩ := cash_pad_len_d20 hU hW hodds
  obtain ⟨-, hcong⟩ := cash_len_exp_d20 hU hW hodds
  exact ⟨hlen, hlb, hq, hx, hcong⟩

end CollatzConjecture.F319CashFull
