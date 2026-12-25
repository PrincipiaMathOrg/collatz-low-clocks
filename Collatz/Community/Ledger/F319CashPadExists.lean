import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashAppend

/-!
[lean-h] Stage40 draft, do-not-submit until follow-up taken.
Existential padding form: some k with V = replicate k false,
total length evens U + k + 5, padding equation in k, cash
congruence. Actual ancestor representation remains a caller
obligation; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashPadExists

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashAppend

theorem cash_pad_exists_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 68 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d0 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 17 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d2 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 65 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d4 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 7 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 77 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d6 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 14 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 80 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d8 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 20 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d10 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 5 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d12 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 62 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d14 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 137 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d16 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 8 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 95 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d18 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

theorem cash_pad_exists_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 206 [ZMOD 243] := by
  obtain ⟨hrep, -, -, hlen, hlb, hq, hcong⟩ :=
    cash_append_d20 hU hW hodds
  exact ⟨V.length, List.append_cancel_left hrep, hlen, hlb, hq, hcong⟩

end CollatzConjecture.F319CashPadExists
