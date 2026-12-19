import Collatz.Community.Ledger.ThreeHeightSixFullRank
import Collatz.Community.Ledger.ThreeHeightSixCallerWallet

/-! # Row 303 height six bought from a larger caller at `ThreeHeightSixRank.W`

Instance of `ThreeHeightSixCallerWallet` for the 50 landed leaves (`ThreeHeightSixLeaves`)
and the successor rank `ThreeHeightSixRank.W`.  For every `B = 235 + 1152k` (row 303, exact
height six) and every caller `C`:

* `paid` : `TriplingAgreementBelowWith ThreeHeightSixRank.W P C` and
  `2102928824402888884224 * 2^34 * B < ThreeHeightSixRank.W C` give `P B ↔ P (9*B-1)`.
  Nothing is assumed about `W B`; no callback at `B` is used.
* `paid_affine` : the pointwise corollary for an affine family `B0 + B1*k` with callers `C k`,
  the cash inequality checked at intercept and slope.
* `paid_of_raised` : if `C` is a bottom caller raised by `K = 2^108` (not `Cheap7`, or itself
  of height six), then `B ≤ 727 * C` already suffices.
-/

namespace CollatzConjecture.ThreeHeightSixCallerWalletRank

open TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7 K)
open ThreeHeightSixGateCertificates (Height6 value Leaf)
open ThreeHeightSixCallerWallet (Tariff Covers)
open private earlier_floor raised shape from Collatz.Community.Ledger.ThreeHeightSixFullRank

/-- The 50 landed leaves cover all of row 303 height six. -/
theorem covers : Covers := by
  intro k
  obtain ⟨l, mem, phase⟩ := List.any_eq_true.mp (ThreeHeightSixLeaves.covered_all k)
  have lc : k % l.period = l.seed := of_decide_eq_true phase
  refine ⟨l, (ThreeHeightSixLeaves.leaf_valid mem).1, k / l.period, ?_⟩
  have form : k = l.seed + l.period * (k / l.period) := by
    have h := Nat.mod_add_div k l.period
    rw [lc] at h
    exact h.symm
  unfold value Leaf.source
  dsimp only
  calc 235 + 1152 * k = 235 + 1152 * (l.seed + l.period * (k / l.period)) := by rw [← form]
    _ = _ := by ring

/-- `ThreeHeightSixRank.W` keeps the companion-seven tariff on the height-six helpers. -/
theorem tariff : Tariff ThreeHeightSixRank.W 2102928824402888884224 :=
  ThreeHeightSixCallerWallet.tariff_of_le_companion fun c cheap away => by
    have fixed : ThreeHeightSixRank.W c = ThreeCompanionSevenRank.W c := ite_eq_left ⟨cheap, away⟩
    exact fixed.le

/-- Row 303 height six from an arbitrary caller with enough cash. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C B : ℕ} (row : B % 1152 = 235)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P C)
    (cash : 2102928824402888884224 * 2^34 * B < ThreeHeightSixRank.W C) :
    P B ↔ P (9 * B - 1) :=
  ThreeHeightSixCallerWallet.of_cover' tariff covers inv row below cash

/-- `Height6 B` is exactly `B % 1152 = 235`; the same statement with `Height6 B`. -/
theorem paid_height6 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C B : ℕ} (height : Height6 B)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P C)
    (cash : 2102928824402888884224 * 2^34 * B < ThreeHeightSixRank.W C) :
    P B ↔ P (9 * B - 1) := by
  obtain ⟨k, rfl⟩ := shape height
  exact paid inv (by omega) below cash

/-- Affine families nested in callers `C k`, cash checked at intercept and slope. -/
theorem paid_affine {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C : ℕ → ℕ} {B0 B1 W0 W1 : ℕ}
    (row0 : B0 % 1152 = 235) (row1 : B1 % 1152 = 0)
    (cash0 : 2102928824402888884224 * 2^34 * B0 < W0)
    (cash1 : 2102928824402888884224 * 2^34 * B1 ≤ W1)
    (k : ℕ) (rank : W0 + W1 * k ≤ ThreeHeightSixRank.W (C k))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (C k)) :
    P (B0 + B1 * k) ↔ P (9 * (B0 + B1 * k) - 1) :=
  ThreeHeightSixCallerWallet.of_cover_affine tariff covers inv row0 row1 cash0 cash1 k rank below

/-- Price floor of a raised bottom caller at the successor rank. -/
theorem raised_floor {C : ℕ} (physical : Bottom C) (scope : ¬ Cheap7 C ∨ Height6 C) :
    81 * K * C ≤ ThreeHeightSixRank.W C := by
  rw [raised scope, show 81 * K * C = K * (81 * C) by ring]
  exact Nat.mul_le_mul_left _ (earlier_floor C physical)

/-- From a raised bottom caller `C`, every height-six `B ≤ 727 * C` is paid. -/
theorem paid_of_raised {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {C B : ℕ} (row : B % 1152 = 235) (physical : Bottom C) (pos : 0 < C)
    (scope : ¬ Cheap7 C ∨ Height6 C) (size : B ≤ 727 * C)
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P C) :
    P B ↔ P (9 * B - 1) := by
  apply paid inv row below
  have factor : 2102928824402888884224 * 2^34 * 727 < 81 * K := by decide +kernel
  calc 2102928824402888884224 * 2^34 * B ≤ 2102928824402888884224 * 2^34 * (727 * C) :=
        Nat.mul_le_mul_left _ size
    _ = (2102928824402888884224 * 2^34 * 727) * C := by ring
    _ < 81 * K * C := Nat.mul_lt_mul_of_pos_right factor pos
    _ ≤ _ := raised_floor physical scope

#print axioms covers
#print axioms tariff
#print axioms paid
#print axioms paid_height6
#print axioms paid_affine
#print axioms raised_floor
#print axioms paid_of_raised

end CollatzConjecture.ThreeHeightSixCallerWalletRank
