import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashQuotRange
/-!
[lean-h] Stage60 draft.
Suffix cap: value=243*m, m+1=2^k, m<=2^k-1,
value<=243*(2^k-1), value+243=243*2^k, 11 cells even d=0..20.
Actual ancestor representation remains a caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashSuffixCap

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashQuotRange

theorem cash_suffix_cap_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 68 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d0 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 7 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 17 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d2 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 5 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 65 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d4 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 2 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 77 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d6 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 9 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 80 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d8 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 20 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d10 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 5 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d12 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 7 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 62 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d14 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 5 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 137 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d16 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 3 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 95 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d18 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

theorem cash_suffix_cap_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m ≤ 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1)
      ∧ (pvalFrom 5 V : ℤ) + 243 = 243 * 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 206 [ZMOD 243] := by
  obtain ⟨k, m, hV, hlen, hform, hm, hm0, hmk, hshift, hevens, hodd, hcong⟩ :=
    cash_quot_range_d20 hU hW hodds
  have hcap : m ≤ 2 ^ k - 1 := by linarith
  have hvcap : (pvalFrom 5 V : ℤ) ≤ 243 * (2 ^ k - 1) := by linarith
  exact ⟨k, m, hV, hlen, hform, hm, hm0, hcap, hvcap, hshift, hevens, hodd, hcong⟩

end CollatzConjecture.F319CashSuffixCap
