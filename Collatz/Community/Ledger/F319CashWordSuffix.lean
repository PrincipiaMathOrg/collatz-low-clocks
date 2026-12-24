import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashSuffixZero
import Collatz.Community.Ledger.F319CashWordForm

/-!
[lean-h] Stage43 draft, do-not-submit until follow-up taken.
Combined word-form and suffix-zero package.
Actual ancestor representation remains a caller
obligation; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashWordSuffix

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashSuffixZero
open CollatzConjecture.F319CashWordForm

theorem cash_word_suffix_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 68 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d0 hU hW hodds
  exact ⟨cash_word_form_d0 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 17 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d2 hU hW hodds
  exact ⟨cash_word_form_d2 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 65 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d4 hU hW hodds
  exact ⟨cash_word_form_d4 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 7 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 77 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d6 hU hW hodds
  exact ⟨cash_word_form_d6 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 14 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 80 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d8 hU hW hodds
  exact ⟨cash_word_form_d8 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 20 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d10 hU hW hodds
  exact ⟨cash_word_form_d10 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 5 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d12 hU hW hodds
  exact ⟨cash_word_form_d12 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 12 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 62 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d14 hU hW hodds
  exact ⟨cash_word_form_d14 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 10 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 137 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d16 hU hW hodds
  exact ⟨cash_word_form_d16 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 8 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 95 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d18 hU hW hodds
  exact ⟨cash_word_form_d18 hU hW hodds, he, hall⟩

theorem cash_word_suffix_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    (∃ k : ℕ, U ++ V = U ++ List.replicate k false
      ∧ odds V = 0
      ∧ (U ++ V).length = evens U + k + 5
      ∧ 9 ≤ (U ++ V).length
      ∧ (pvalFrom 5 V : ℤ) = 243 * (2 ^ k - 1 : ℤ)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 206 [ZMOD 243])
      ∧ evens V = V.length
      ∧ (∀ b ∈ V, b = false) := by
  obtain ⟨-, he, hall, -, -⟩ :=
    cash_suffix_zero_d20 hU hW hodds
  exact ⟨cash_word_form_d20 hU hW hodds, he, hall⟩

end CollatzConjecture.F319CashWordSuffix
