import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319SuffixQ
import Collatz.Community.Ledger.F319CashPad

/-!
[lean-h] Stage32 draft, DO NOT SUBMIT until stage31 lands
and its follow-up is taken; proof untested locally.
CashPad padding decomposition joined with explicit suffix
q = 2^V.length - 1 and the prefix ancestor equation.
Actual ancestor representation and cash/padding conclusion
remain caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashPadQ

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319SuffixQ
open CollatzConjecture.F319CashPad

theorem cash_pad_q_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 68 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 68 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d0 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d0 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 17 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 17 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d2 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d2 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 65 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 65 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d4 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d4 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 77 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 77 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d6 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d6 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 80 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 80 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d8 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d8 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 20 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 20 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d10 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d10 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 5 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 5 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d12 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d12 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 62 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 62 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d14 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d14 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 137 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 137 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d16 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d16 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 95 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 95 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d18 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d18 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

theorem cash_pad_q_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    evens (U ++ V) = evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 206 [ZMOD 243]
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ ∃ (x : ℤ),
          (2 ^ U.length * 206 : ℤ) = pval U + 243 * x := by
  obtain ⟨-, -, -, hsplit, -, -, hcong⟩ :=
    cash_pad_d20 hU hW hodds
  obtain ⟨-, hq, x, hx⟩ := suffix_q_d20 hU hW hodds
  exact ⟨hsplit, hcong, hq, x, hx⟩

end CollatzConjecture.F319CashPadQ
