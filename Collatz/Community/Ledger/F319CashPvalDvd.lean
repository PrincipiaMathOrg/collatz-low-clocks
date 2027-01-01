import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashEvensBound
/-!
[lean-h] Stage48 draft.
243 divides suffix pvalFrom and pvalFrom+243=243*2^k, 11 cells even d=0..20.
Actual ancestor representation remains a caller
obligation; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashPvalDvd

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashEvensBound

theorem cash_pval_dvd_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 68 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d0 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 7 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 17 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d2 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 5 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 65 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d4 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 2 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 77 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d6 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 9 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 80 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d8 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 20 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d10 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 5 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d12 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 7 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 62 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d14 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 5 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 137 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d16 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 3 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 95 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d18 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

theorem cash_pval_dvd_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 206 [ZMOD 243] := by
  obtain ⟨k, hV, -, hevens, -, -, hodd, hpval, hcong⟩ :=
    cash_evens_bound_d20 hU hW hodds
  refine ⟨k, hV, ⟨2 ^ k - 1, hpval⟩, by rw [hpval]; ring, hevens, hodd, hcong⟩

end CollatzConjecture.F319CashPvalDvd
