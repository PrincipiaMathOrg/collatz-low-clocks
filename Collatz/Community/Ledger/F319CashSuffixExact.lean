import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashWordSuffix
/-!
[lean-h] Stage44 draft.
Exact suffix form V=replicate k false with V.length=k, total odds=5, evens/length split, 11 cells even d=0..20.
Actual ancestor representation remains a caller
obligation; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashSuffixExact

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashWordSuffix

theorem cash_suffix_exact_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 68 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d0 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 17 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d2 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 65 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d4 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 7 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 77 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d6 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 14 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 80 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d8 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 20 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d10 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 5 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d12 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 62 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d14 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 137 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d16 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 8 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 95 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d18 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

theorem cash_suffix_exact_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, V = List.replicate k false
      ∧ V.length = k
      ∧ odds (U ++ V) = 5
      ∧ evens (U ++ V) = evens U + k
      ∧ (U ++ V).length = U.length + k
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 206 [ZMOD 243] := by
  obtain ⟨⟨k, hrep, hoddV, -, hlb, hpval, hcong⟩, heV, -⟩ :=
    cash_word_suffix_d20 hU hW hodds
  have hV : V = List.replicate k false :=
    List.append_cancel_left hrep
  have hk : V.length = k := by rw [hV]; simp
  refine ⟨k, hV, hk, ?_, ?_, ?_, hlb, hpval, hcong⟩
  · rw [odds_append, hU, hoddV]
  · rw [evens_append, heV, hk]
  · simp [List.length_append, hk]

end CollatzConjecture.F319CashSuffixExact
