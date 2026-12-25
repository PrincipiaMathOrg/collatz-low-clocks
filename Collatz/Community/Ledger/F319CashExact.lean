import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashAncestor
import Collatz.Community.Ledger.F319CashMod
import Collatz.Community.Ledger.F319CashJoin

/-!
[lean-h] Stage28: exact odds/length form of joined cash package.
At an odds-5 prefix with total odds <= 5, total odds are exactly 5
and length = evens + 5, joined with evens bound and full-word
cash congruence mod 243, even d=0..20. Actual ancestor
representation and padding conclusion remain caller
obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashExact

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashAncestor
open CollatzConjecture.F319CashMod
open CollatzConjecture.F319CashJoin

theorem cash_exact_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 4 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 68 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d0 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 7 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 17 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d2 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 5 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 65 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d4 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 2 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 77 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d6 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 9 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 80 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d8 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 4 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 20 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d10 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 4 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 5 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d12 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 7 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 62 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d14 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 5 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 137 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d16 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 3 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 95 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d18 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

theorem cash_exact_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds (U ++ V) = 5
      ∧ (U ++ V).length = evens (U ++ V) + 5
      ∧ 4 ≤ evens (U ++ V)
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (U ++ V).length * 206 [ZMOD 243] := by
  obtain ⟨hev, hlen, hcong⟩ := cash_join_d20 hU hW hodds
  have hodd : odds (U ++ V) = 5 := by
    rw [odds_append, hU] at hodds ⊢
    omega
  have hsum := odds_add_evens (U ++ V)
  exact ⟨hodd, by omega, hev, hcong⟩

end CollatzConjecture.F319CashExact
