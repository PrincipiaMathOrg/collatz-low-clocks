import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashFinalBounds
/-!
[lean-h] Stage64 draft.
Final quotient: m=2^k-1, value=243*m, m+1=2^k, 0<=m<2^k.
11 cells even d=0..20.
Actual ancestor representation remains a caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashFinalQuot

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashFinalBounds

theorem cash_final_quot_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 68 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d0 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 7 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 17 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d2 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 5 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 65 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d4 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 2 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 77 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d6 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 9 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 80 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d8 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 20 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d10 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 5 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d12 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 7 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 62 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d14 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 5 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 137 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d16 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 3 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 95 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d18 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

theorem cash_final_quot_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    ∃ k : ℕ, ∃ m : ℤ, V = List.replicate k false
      ∧ (U ++ V).length = U.length + k
      ∧ m = 2 ^ k - 1
      ∧ (pvalFrom 5 V : ℤ) = 243 * m
      ∧ m + 1 = 2 ^ k
      ∧ 0 ≤ m
      ∧ m < 2 ^ k
      ∧ 4 ≤ evens (U ++ V)
      ∧ odds (U ++ V) = 5
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens (U ++ V) + 5) * 206 [ZMOD 243] := by
  obtain ⟨k, hV, hlen, hexact, hnn, hlt, hdvd, hshift, hevens, hodd, hcong⟩ :=
    cash_final_bounds_d20 hU hW hodds
  have hpow : (0:ℤ) < 2 ^ k := by positivity
  exact ⟨k, 2 ^ k - 1, hV, hlen, rfl, hexact, by ring, by linarith, by linarith, hevens, hodd, hcong⟩

end CollatzConjecture.F319CashFinalQuot
