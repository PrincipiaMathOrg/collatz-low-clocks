import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashPrefixExact
/-!
[lean-h] Stage46 draft.
Combined exact suffix/prefix package with congruence exponent evens+k+5, 11 cells even d=0..20.
Actual ancestor representation remains a caller
obligation; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashCombined

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashPrefixExact

theorem cash_combined_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 68 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d0 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 17 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d2 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 65 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d4 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 7 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 77 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d6 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 14 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 80 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d8 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 20 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d10 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 5 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d12 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 62 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d14 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 137 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d16 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 8 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 95 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d18 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

theorem cash_combined_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ U.length = evens U + 5
      ∧ (U ++ V).length = evens U + k + 5
      ∧ evens (U ++ V) = evens U + k
      ∧ odds (U ++ V) = 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + k + 5) * 206 [ZMOD 243] := by
  obtain ⟨k, hV, hUlen, hlen, hev, hodd, hlb, hpval, hcong⟩ :=
    cash_prefix_exact_d20 hU hW hodds
  have hk : V.length = k := by rw [hV]; simp
  exact ⟨k, hV, hk, hUlen, hlen, hev, hodd, by omega, hpval, hcong⟩

end CollatzConjecture.F319CashCombined
