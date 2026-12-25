import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashAncestor
import Collatz.Community.Ledger.F319CashMod
import Collatz.Community.Ledger.F319CashJoin
import Collatz.Community.Ledger.F319CashExact
import Collatz.Community.Ledger.F319CashExp
import Collatz.Community.Ledger.F319SuffixEven

/-!
[lean-h] Stage30: cash package with all-even suffix.
Odds-5 prefix, total odds <= 5: suffix V all false, exact
odds/length, evens bound, cash congruence exponent evens+5,
even d=0..20. Actual ancestor representation and padding
conclusion remain caller obligations; Step-on-S/Gamma NOT
established.
-/

namespace CollatzConjecture.F319CashSuffix

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashAncestor
open CollatzConjecture.F319CashMod
open CollatzConjecture.F319CashJoin
open CollatzConjecture.F319CashExact
open CollatzConjecture.F319CashExp
open CollatzConjecture.F319SuffixEven

theorem cash_suffix_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 4 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 68 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d0 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 7 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 17 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d2 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 5 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 65 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d4 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 2 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 77 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d6 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 9 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 80 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d8 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 4 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 20 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d10 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 4 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 5 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d12 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 7 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 62 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d14 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 5 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 137 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d16 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 3 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 95 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d18 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

theorem cash_suffix_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 4 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 206 [ZMOD 243] := by
  obtain ⟨hodd, hlen, hev, hcong⟩ :=
    cash_exp_d20 hU hW hodds
  have hV : odds V = 0 := odds_suffix_eq_zero hU hodds
  exact ⟨hV, all_false_of_odds_eq_zero hV, hodd, hlen, hev,
    hcong⟩

end CollatzConjecture.F319CashSuffix
