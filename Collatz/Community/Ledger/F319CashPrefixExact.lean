import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashSuffixExact
/-!
[lean-h] Stage45 draft.
Prefix length evens+5 and total length/congruence exponent in evens+k+5 form, 11 cells even d=0..20.
Actual ancestor representation remains a caller
obligation; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashPrefixExact

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashSuffixExact

theorem cash_prefix_exact_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 9 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 68 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d0 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 12 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 17 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d2 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 10 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 65 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d4 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 7 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 77 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d6 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 14 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 80 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d8 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 9 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 20 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d10 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 9 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 5 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d12 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 12 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 62 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d14 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 10 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 137 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d16 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 8 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 95 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d18 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

theorem cash_prefix_exact_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 9 ≤ evens U + k + 5
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 206 [ZMOD 243] := by
  obtain ⟨k, hV, -, hodd, hev, hlen, hlb, hpval, hcong⟩ :=
    cash_suffix_exact_d20 hU hW hodds
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    omega
  have hlen2 : (U ++ V).length = evens U + k + 5 := by
    rw [hlen, hUlen]; omega
  refine ⟨k, hV, hUlen, hlen2, hev, hodd, ?_, hpval, ?_⟩
  · omega
  · rwa [hlen2] at hcong

end CollatzConjecture.F319CashPrefixExact
