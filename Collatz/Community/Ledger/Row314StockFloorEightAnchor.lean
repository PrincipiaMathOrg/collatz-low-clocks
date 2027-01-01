import Collatz.Community.Ledger.Row314MiddleFloorEightAnchor

namespace CollatzConjecture.Row314StockFloorEightAnchor
open private Form Gate Gate.form value sideGates
  from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
open private focus parameter donor
  from Collatz.Community.Ledger.Row314MiddleFloorEightAnchor

private theorem caller_unchanged (L j : ℕ) :
    let l := 29990 + 131072*j
    let g := 8683214126995215154 + 398899581594900627456*l
    Row314MiddleFootprints.weight L g =
      Row314TwoFamilyIndependentFootprints.weight L g := by
  dsimp only
  let l := 29990 + 131072*j
  have eq : value (Gate.form focus) (parameter l) =
      8683214126995215154 + 398899581594900627456*l := by
    dsimp [value, focus, parameter]
    ring
  have mem : focus ∈ sideGates := by simp [focus, sideGates]
  have hit := donor mem (parameter l)
  rw [eq] at hit
  have low : Row314LocalizedFootprints.LowDonors
      (8683214126995215154 + 398899581594900627456*l) := Or.inr (Or.inl hit)
  have off : ¬Row314MiddleRaise.Promoted Row314MiddleFootprints.Allowed
      (8683214126995215154 + 398899581594900627456*l) :=
    fun promoted => promoted.2.2.2.1 (Or.inl low)
  exact Row314MiddleRaise.weight_eq off L

/-- The same fourteen purchases are licensed at the original stock-rank caller. -/
theorem floor_eight_stock_paid {P : ℕ → Prop}
    (inv : ∀ n : ℕ, P n ↔ P (shortcutStep n)) (L j : ℕ) :
    let l := 29990 + 131072 * j
    let g := 8683214126995215154 + 398899581594900627456 * l
    TriplingAgreementBelowWith (Row314TwoFamilyIndependentFootprints.weight L) P g →
      (P g ↔ P (9 * g - 1)) := by
  dsimp only
  intro below
  apply Row314MiddleFloorEightAnchor.floor_eight_anchor_paid inv L j
  intro d positive row less
  apply below d positive row
  have lower := Row314MiddleRaise.weight_le Row314MiddleFootprints.Allowed L d
  have same := caller_unchanged L j
  dsimp only at same
  exact (lower.trans_lt less).trans_eq same

#print axioms floor_eight_stock_paid
end CollatzConjecture.Row314StockFloorEightAnchor
