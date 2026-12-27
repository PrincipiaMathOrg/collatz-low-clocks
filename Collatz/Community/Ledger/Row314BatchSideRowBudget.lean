import Collatz.Community.Ledger.Row314BatchMixedPrice

namespace CollatzConjecture.Row314BatchSideRowBudget

open Row314BatchRetainedShield (stock K)
open Row314BatchShieldCrossed (cost)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open private floor_old from Collatz.Community.Ledger.ThreeRow224Price
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield

set_option exponentiation.threshold 2048

/-- All settled side-row comparisons keep the large multiplier of the tariff.
    A closed side-row theorem can still have expensive induction premises. -/
theorem stock_floor {c : ℕ} (side : c%288=244 ∨ c%144=91) :
    2^640*c ≤ stock c := by
  classical
  have bottom : TriplingNineStackedThree.Bottom c := side.elim Or.inl (Or.inr ∘ Or.inl)
  have off : c%288≠82 := by omega
  have raw : c ≤ Row224FourHeights.weight scale c := by
    by_cases live : ThreeRow224Price.Live c
    · unfold Row224FourHeights.weight
      rw [ThreeRow224Price.at_live live]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<scale) _)
    · simp only [Row224FourHeights.weight,ThreeRow224Price.W,if_neg live]
      exact (floor_old bottom).trans (Nat.le_mul_of_pos_left _ (by decide))
  change 2^640*c ≤ ThreeRow314Price.weight scale _ (Row314TariffBottom.ceiling Row314FootRank.high) c
  rw [ThreeRow314Price.at_protected (fun yes => off yes.2)]
  exact Nat.mul_le_mul (by decide +kernel) raw

/-- Exact necessary size for a direct purchase on either side row from a
    physical height-one Shield. This also holds if the buyer is marked. -/
theorem necessary {c b : ℕ} (side : c%288=244 ∨ c%144=91)
    (one : b%576=82) (bs : Shield b) (extra : ℕ → Prop)
    (funded : cost extra c<cost extra b) : 2^610*c<b := by
  classical
  have left : cost extra c=K*stock c :=
    Row314CostlyTerminalLift.at_retained (fun h => by
      have := h.1.1
      omega)
  have right : stock b=2^30*b := shield_stock one bs
  have lt := funded.trans_le (Row314BatchMixedPrice.ceiling extra b)
  rw [left,right] at lt
  have scaled := (stock_floor side).trans_lt (Nat.lt_of_mul_lt_mul_left lt)
  have factor : (2:ℕ)^640=2^30*2^610 := by decide +kernel
  rw [factor,Nat.mul_assoc] at scaled
  exact Nat.lt_of_mul_lt_mul_left scaled

/-- The row-303 intermediate on ray 12 and the first row-224 gate of its
    existing shift proof both violate the size condition for every parameter. -/
theorem ray12 (extra : ℕ → Prop) (t : ℕ) :
    let x := 173067324562+97844723712*t
    let w := 64900246699+36691771392*t
    let gate := 1812+512*(3*w-1)
    ¬cost extra w<cost extra x ∧ ¬cost extra gate<cost extra x := by
  let x := 173067324562+97844723712*t
  let w := 64900246699+36691771392*t
  let gate := 1812+512*(3*w-1)
  have one : x%576=82 := by dsimp only [x]; omega
  have bs : Shield x := Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray12 t)
  have ws : w%144=91 := by dsimp only [w]; omega
  have gs : gate%288=244 := by dsimp only [gate,w]; omega
  have cheap : x≤4*w ∧ x≤gate := by dsimp only [x,gate,w]; omega
  have bound : 4 ≤ (2:ℕ)^610 := by decide +kernel
  exact ⟨fun hit => (not_lt_of_ge (cheap.1.trans (Nat.mul_le_mul_right w bound)))
      (necessary (Or.inr ws) one bs extra hit),
    fun hit => (not_lt_of_ge (cheap.2.trans (Nat.le_mul_of_pos_left gate (by decide : 0<2^610))))
      (necessary (Or.inl gs) one bs extra hit)⟩

#print axioms necessary
#print axioms ray12
end CollatzConjecture.Row314BatchSideRowBudget
