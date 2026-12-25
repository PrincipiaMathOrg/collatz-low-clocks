import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashPadQ
import Collatz.Community.Ledger.F319CashPadLen

/-!
[lean-h] Stage34 (lean-1574e815ada0).
Cash congruence with exponent exactly the total word length:
pval (U ++ V) = 2^(U ++ V).length * c (mod 243).
Actual ancestor representation and cash/padding conclusion
remain caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashLenExp

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashPadQ
open CollatzConjecture.F319CashPadLen

theorem cash_len_exp_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 68 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d0 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d0 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 17 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d2 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d2 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 65 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d4 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d4 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 77 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d6 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d6 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 80 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d8 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d8 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 20 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d10 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d10 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 5 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d12 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d12 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 62 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d14 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d14 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 137 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d16 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d16 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 95 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d18 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d18 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

theorem cash_len_exp_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (U ++ V).length = evens U + V.length + 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 206 [ZMOD 243] := by
  obtain ⟨hlen, -, -, -⟩ := cash_pad_len_d20 hU hW hodds
  obtain ⟨-, hcong, -, -⟩ := cash_pad_q_d20 hU hW hodds
  rw [hlen]
  exact ⟨rfl, hcong⟩

end CollatzConjecture.F319CashLenExp
