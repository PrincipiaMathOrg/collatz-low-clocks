import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashFinalPackage11
/-!
[lean-h] Stage83 draft.
Final package12: 972 <= value+972.
11 cells even d=0..20.
Actual ancestor representation remains a caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashFinalPackage12

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashFinalPackage11

theorem cash_final_package12_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 68 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d0 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 7 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 17 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d2 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 5 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 65 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d4 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 2 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 77 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d6 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 9 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 80 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d8 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 20 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d10 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 5 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d12 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 7 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 62 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d14 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 5 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 137 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d16 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 3 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 95 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d18 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

theorem cash_final_package12_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1)
      ∧ (243 : ℤ) ∣ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 0 ≤ (pvalFrom 5 V : ℤ)
      ∧ (pvalFrom 5 V : ℤ) < 243 * 2 ^ k
      ∧ ∃ q : ℤ, (pvalFrom 5 V : ℤ) = 243 * q ∧ q = 2 ^ k - 1 ∧ 0 ≤ q
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 243)
      ∧ 243 ≤ (pvalFrom 5 V : ℤ) + 243
      ∧ (pvalFrom 5 V : ℤ) + 243 ≤ 243 * 2 ^ k
      ∧ (pvalFrom 5 V : ℤ) + 486 = 243 * (2 ^ k + 1)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 486)
      ∧ 486 ≤ (pvalFrom 5 V : ℤ) + 486
      ∧ (pvalFrom 5 V : ℤ) + 486 ≤ 243 * (2 ^ k + 1)
      ∧ (pvalFrom 5 V : ℤ) + 729 = 243 * (2 ^ k + 2)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 729)
      ∧ 729 ≤ (pvalFrom 5 V : ℤ) + 729
      ∧ (pvalFrom 5 V : ℤ) + 729 ≤ 243 * (2 ^ k + 2)
      ∧ (pvalFrom 5 V : ℤ) + 972 = 243 * (2 ^ k + 3)
      ∧ (243 : ℤ) ∣ ((pvalFrom 5 V : ℤ) + 972)
      ∧ 972 ≤ (pvalFrom 5 V : ℤ) + 972
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 206 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, hevens, hodd, hcong⟩ :=
    cash_final_package11_d20 hU hW hodds
  have hpow : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact ⟨k, hV, hlen, hexact, hdvd, hshift, hnonneg, hlt, hq, hqA, hqB, hqC, hshiftdvd, hshiftlo, hshifthi, h486, h74, h75, h76, h77, h78, h79, h80, h81, h82, by linarith [hnonneg], hevens, hodd, hcong⟩

end CollatzConjecture.F319CashFinalPackage12
