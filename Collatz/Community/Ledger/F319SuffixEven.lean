import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319ExplicitAncestor

/-!
[lean-h] Stage22: suffix-even package.
At an odds-5 prefix of a feasible word of total odds <= 5,
the suffix V is all-even (odds V = 0, every entry false),
total length >= gmin(d)+5, with explicit ancestor equation.
Actual ancestor representation and cash/padding remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319SuffixEven

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319ExplicitAncestor

theorem odds_suffix_eq_zero {U V : List Bool}
    (hU : odds U = 5) (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0 := by
  rw [odds_append, hU] at hodds
  omega

theorem all_false_of_odds_eq_zero {V : List Bool}
    (h : odds V = 0) : ∀ b ∈ V, b = false := by
  induction V with
  | nil => intro b hb; simp at hb
  | cons a V ih =>
    cases a with
    | false =>
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · rfl
      · exact ih (by simpa [odds] using h) b hb
    | true =>
      simp [odds] at h

theorem suffix_even_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 68 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d0 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    12 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 17 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d2 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    10 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 65 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d4 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    7 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 77 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d6 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    14 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 80 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d8 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 20 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d10 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 5 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d12 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    12 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 62 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d14 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    10 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 137 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d16 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    8 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 95 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d18 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

theorem suffix_even_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    9 ≤ (U ++ V).length
      ∧ odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ ∃ (x q : ℤ),
          (2 ^ U.length * 206 : ℤ) = pval U + 243 * x
          ∧ (pvalFrom 5 V : ℤ) = 243 * q := by
  obtain ⟨hev, x, q, hx, hq⟩ := cash_explicit_d20 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  have hlen := odds_add_evens (U ++ V)
  rw [odds_append, hU, hV] at hlen
  exact ⟨by omega, hV, all_false_of_odds_eq_zero hV, x, q, hx, hq⟩

end CollatzConjecture.F319SuffixEven
