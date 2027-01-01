import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert
import Collatz.Community.Ledger.F319CashSuffix

/-!
[lean-h] Stage31: cash package with explicit padding count.
Odds-5 prefix, total odds <= 5: all-even suffix V contributes
exactly V.length evens, so evens (U ++ V) = evens U + V.length
and the cash congruence exponent is evens U + V.length + 5.
Actual ancestor representation and padding conclusion remain
caller obligations; Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319CashPad

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319CashSuffix

theorem evens_eq_length_of_odds_eq_zero {V : List Bool}
    (hV : odds V = 0) : evens V = V.length := by
  have h := odds_add_evens V
  rw [hV] at h
  omega

theorem cash_pad_d0 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 0) (targetC 0) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 4 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 68 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d0 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d2 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 2) (targetC 2) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 7 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 17 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d2 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d4 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 4) (targetC 4) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 5 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 65 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d4 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d6 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 6) (targetC 6) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 2 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 77 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d6 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d8 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 8) (targetC 8) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 9 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 80 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d8 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d10 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 10) (targetC 10) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 4 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 20 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d10 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d12 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 12) (targetC 12) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 4 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 5 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d12 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d14 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 14) (targetC 14) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 7 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 62 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d14 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d16 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 16) (targetC 16) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 5 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 137 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d16 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d18 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 18) (targetC 18) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 3 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 95 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d18 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

theorem cash_pad_d20 {U V : List Bool}
    (hU : odds U = 5)
    (hW : FeasibleWordC (zcellC 20) (targetC 20) (U ++ V))
    (hodds : odds (U ++ V) ≤ 5) :
    odds V = 0
      ∧ (∀ b ∈ V, b = false)
      ∧ evens V = V.length
      ∧ evens (U ++ V) = evens U + V.length
      ∧ U.length = evens U + 5
      ∧ 4 ≤ evens U + V.length
      ∧ (pval (U ++ V) : ℤ)
          ≡ 2 ^ (evens U + V.length + 5) * 206 [ZMOD 243] := by
  obtain ⟨hV, hall, -, -, hev, hcong⟩ :=
    cash_suffix_d20 hU hW hodds
  have hVe : evens V = V.length :=
    evens_eq_length_of_odds_eq_zero hV
  have hsplit : evens (U ++ V) = evens U + V.length := by
    rw [evens_append, hVe]
  have hUlen : U.length = evens U + 5 := by
    have h := odds_add_evens U
    rw [hU] at h
    omega
  rw [hsplit] at hev hcong
  exact ⟨hV, hall, hVe, hsplit, hUlen, hev, hcong⟩

end CollatzConjecture.F319CashPad
