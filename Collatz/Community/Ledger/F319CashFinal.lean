import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashPad
import Collatz.Community.Ledger.F319CashPadAll

/-!
[lean-h] Stage37 (lean-82191e9b21e8).
Maximal cash package: CashPadAll joined with CashPad evens
split. Every entry of V is false, odds V = 0, odds (U ++ V) = 5,
evens V = V.length, evens (U ++ V) = evens U + V.length,
U.length = evens U + 5, exact total length, cell bound, suffix
padding equation, prefix ancestor equation, cash congruence.
Actual ancestor representation and cash/padding conclusion
remain caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashFinal

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashPad
open CollatzConjecture.F319CashPadAll

theorem cash_final_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 68 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 68 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d0 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d0 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 17 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 17 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d2 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d2 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 65 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 65 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d4 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d4 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 7 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 77 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 77 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d6 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d6 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 14 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 80 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 80 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d8 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d8 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 20 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 20 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d10 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d10 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 5 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 5 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d12 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d12 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 62 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 62 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d14 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d14 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 137 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 137 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d16 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d16 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 8 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 95 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 95 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d18 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d18 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

theorem cash_final_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∀ b ∈ V, b = false)
      ∧ odds V = 0
      ∧ odds (U ++ V) = 5
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + V.length + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ V.length - 1 : ℤ)
      ∧ (∃ (x : ℤ),
          (2 ^ U.length * 206 : ℤ) = pval U + 243 * x)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 206 [ZMOD 243] := by
  obtain ⟨hVall, hVo, hlen, hlb, hq, hx, hcong⟩ :=
    cash_pad_all_d20 hU hW hodds
  obtain ⟨-, -, hVe, hsplit, hUlen, -, -⟩ :=
    cash_pad_d20 hU hW hodds
  have htot : odds (U ++ V) = 5 := by
    rw [odds_append, hU, hVo]
  exact ⟨hVall, hVo, htot, hVe, hsplit, hUlen, hlen, hlb, hq, hx, hcong⟩

end CollatzConjecture.F319CashFinal
