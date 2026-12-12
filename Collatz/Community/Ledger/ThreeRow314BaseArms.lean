import Collatz.Community.Ledger.ThreeRow314BaseArmsA
import Collatz.Community.Ledger.ThreeRow314BaseArmsB

/-! # The row-314 clause of `ThreeRow303Closed` is paid at its own rank

`ThreeRow303Closed.residue_agreement_iff_remaining` (rank `ThreeRow303Closed.weight =
ThreeLowPairRank.W (2^34)`) leaves two clauses: row 224 below height eight and the old row-314
guard. At that rank every row-303 number is lifted, so the row-303 helpers of
`ThreeRow314StoppedArms` are no longer affordable. The seven stopped-arm certificates of
`ThreeRow314BaseArmsA/B` use row-224 helpers of height below eight only (110 gates in all), so they
hold at every rank function satisfying `LowOK` and `CallerOK`, in particular at
`ThreeRow303Closed.weight`. This respects the lift order in which rows 224 and 314 stay at base
level and row 303 is lifted.

## Main results
* `row314_of`, `row314`: every row-314 parent of the old guard is paid.
* `residue_agreement_iff_row224`, `collatz_iff_row224`, `open_steps_iff_row224`: the
  `ThreeRow303Closed` criterion with the row-314 clause removed; only the row-224 clause
  `¬ 2^8 ∣ 56 + 72 k` remains (row-224 heights 3 to 7, at `ThreeRow303Closed.weight`).
  Note: `Row314ClosedAboveTwoHeights` (another rank) leaves fewer cases; this file gives an
  independent route with fewer gates whose certificates are generic in the rank.
-/

namespace CollatzConjecture.ThreeRow314BaseArms

open TriplingNineStackedThree ThreeRow314BaseArmsCore ThreeRow314BaseArmsA ThreeRow314BaseArmsB

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Every row-314 parent left open by `ThreeRow303Closed.Remaining` is paid at any rank function
that keeps row-224 helpers of height below eight at their companion-seven price and charges
row-314 callers at least their companion-seven price; the helpers are row-224 only. -/
theorem row314_of {W : ℕ → ℕ} (hl : LowOK W) (hc : CallerOK W) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ)
    (hn : ¬ ((2^6 ∣ 46 + 162 * h) ∨ (2^7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19)))
    (bl : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  by_cases h1 : h % 2 = 0
  · obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t := ⟨h / 2, by omega⟩
    rw [show 82 + 288 * (2 * t) = 82 + 576 * t by ring] at bl ⊢
    exact ownOne_stopped hl hc hp t bl
  by_cases h4 : h % 16 = 1
  · obtain ⟨t, rfl⟩ : ∃ t, h = 1 + 16 * t := ⟨h / 16, by omega⟩
    rw [show 82 + 288 * (1 + 16 * t) = 370 + 4608 * t by ring] at bl ⊢
    exact ownFour_stopped hl hc hp t bl
  by_cases h5 : h % 32 = 9
  · obtain ⟨t, rfl⟩ : ∃ t, h = 9 + 32 * t := ⟨h / 32, by omega⟩
    rw [show 82 + 288 * (9 + 32 * t) = 2674 + 9216 * t by ring] at bl ⊢
    exact ownFive_stopped hl hc hp t bl
  by_cases h3 : h % 8 = 5
  · obtain ⟨t, rfl⟩ : ∃ t, h = 5 + 8 * t := ⟨h / 8, by omega⟩
    rw [show 82 + 288 * (5 + 8 * t) = 1522 + 2304 * t by ring] at bl ⊢
    exact ownThree_stopped hl hc hp t bl
  by_cases h26 : h % 16 = 3
  · obtain ⟨t, rfl⟩ : ∃ t, h = 3 + 16 * t := ⟨h / 16, by omega⟩
    rw [show 82 + 288 * (3 + 16 * t) = 946 + 4608 * t by ring] at bl ⊢
    exact ownTwoSix_stopped hl hc hp t bl
  by_cases hs : h % 32768 = 20871
  · obtain ⟨t, rfl⟩ : ∃ t, h = 20871 + 32768 * t := ⟨h / 32768, by omega⟩
    rw [show 82 + 288 * (20871 + 32768 * t) = 6010930 + 9437184 * t by ring] at bl ⊢
    exact special_stopped hl hc hp t bl
  by_cases h25 : h % 8 = 7
  · obtain ⟨t, rfl⟩ : ∃ t, h = 7 + 8 * t := ⟨h / 8, by omega⟩
    rw [show 82 + 288 * (7 + 8 * t) = 2098 + 2304 * t by ring] at bl ⊢
    exact ownTwoFive_stopped hl hc hp t (by omega) bl
  exfalso
  apply hn
  by_cases h11 : h % 16 = 11
  · right; left
    obtain ⟨k, rfl⟩ : ∃ k, h = 11 + 16 * k := ⟨h / 16, by omega⟩
    exact ⟨19 + 27 * k, by ring⟩
  · left
    obtain ⟨k, rfl⟩ : ∃ k, h = 25 + 32 * k := ⟨h / 32, by omega⟩
    exact ⟨64 + 81 * k, by ring⟩

/-- The row-314 clause of `ThreeRow303Closed.Remaining`, discharged at its rank. -/
theorem row314 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ)
    (hn : ¬ ((2^6 ∣ 46 + 162 * h) ∨ (2^7 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4^(g + 11) * w ∧ (3^(g + 8) * w) % 32 = 19)))
    (bl : TriplingAgreementBelowWith ThreeRow303Closed.weight P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) :=
  row314_of weight_low weight_caller hp h hn bl

/-- What is left of `ThreeRow303Closed.Remaining`: the row-224 low guard alone. -/
def Remaining224 (P : ℕ → Prop) : Prop :=
  ∀ k, ¬2^8 ∣ 56 + 72 * k → TriplingAgreementBelowWith ThreeRow303Closed.weight P (244 + 288 * k) →
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))

theorem remaining_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ThreeRow303Closed.Remaining P ↔ Remaining224 P :=
  ⟨fun r => r.1, fun r => ⟨r, fun h hn bl => row314 hp h hn bl⟩⟩

/-- The `ThreeRow303Closed` criterion with its row-314 clause removed: tripling agreement on `n ≡ 1 mod 9`
is equivalent to the row-224 clause (own height below eight) alone. -/
theorem residue_agreement_iff_row224 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔ Remaining224 P :=
  (ThreeRow303Closed.residue_agreement_iff_remaining hp).trans (remaining_iff hp)

theorem collatz_iff_row224 : (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining224 ReachesOne :=
  ThreeRow303Closed.collatz_iff_remaining.trans (remaining_iff invariant)

theorem open_steps_iff_row224 :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining224 ReachesOne :=
  ThreeRow303Closed.open_steps_iff_remaining.trans (remaining_iff invariant)

#print axioms row314_of
#print axioms row314
#print axioms residue_agreement_iff_row224
#print axioms collatz_iff_row224
#print axioms open_steps_iff_row224

end CollatzConjecture.ThreeRow314BaseArms
