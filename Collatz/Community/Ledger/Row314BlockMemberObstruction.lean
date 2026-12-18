import Mathlib.Tactic

namespace CollatzConjecture.Row314BlockMemberObstruction

/-- Block members `c = 10 + 144k` have residue 10 or 154 mod 288. -/
theorem block_mod288 (k : ℕ) :
    (10 + 144 * k) % 288 = 10 ∨ (10 + 144 * k) % 288 = 154 := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩ <;> omega

/-- Hence a block member is never Live, under the explicit hypothesis
    that Live points have residue 82 or 244 mod 288 (n-21f5b68a25). -/
theorem block_not_live (Live : ℕ → Prop)
    (hlive : ∀ c, Live c → c % 288 = 82 ∨ c % 288 = 244) (k : ℕ) :
    ¬ Live (10 + 144 * k) := by
  intro h
  rcases hlive _ h with h1 | h1 <;>
    rcases block_mod288 k with h2 | h2 <;> omega

/-- Middle weight lower bound from the stated formula
    `weight_L(c) = Ceil * L^4 * w303(c)` with `L^4 > 2^308`,
    `Ceil ≥ 1`, `w303(c) ≥ 1`: weight exceeds `2^308`. -/
theorem weight_gt (Ceil L w weight : ℕ)
    (hweight : weight = Ceil * L ^ 4 * w)
    (hL : 2 ^ 308 < L ^ 4) (hCeil : 1 ≤ Ceil) (hw : 1 ≤ w) :
    2 ^ 308 < weight := by
  rw [hweight]
  calc 2 ^ 308 < L ^ 4 := hL
    _ ≤ Ceil * L ^ 4 * w := by
        have h1 : L ^ 4 ≤ Ceil * L ^ 4 := Nat.le_mul_of_pos_left _ hCeil
        have h2 : Ceil * L ^ 4 ≤ Ceil * L ^ 4 * w :=
          Nat.le_mul_of_pos_right _ hw
        omega

/-- Price obstruction, multiplicative form of
    `log2 p > 243 + log2 Ceil + log2 w303(c)`:
    a transfer price `p > 2^243 * Ceil * w` with `Ceil, w ≥ 1`
    admits no bridge with `p ≤ 2^243`. -/
theorem no_bridge_price_le (p Ceil w : ℕ)
    (hprice : 2 ^ 243 * Ceil * w < p)
    (hCeil : 1 ≤ Ceil) (hw : 1 ≤ w) :
    ¬ p ≤ 2 ^ 243 := by
  intro hp
  have h1 : 2 ^ 243 ≤ 2 ^ 243 * Ceil :=
    Nat.le_mul_of_pos_right _ hCeil
  have h2 : 2 ^ 243 * Ceil ≤ 2 ^ 243 * Ceil * w :=
    Nat.le_mul_of_pos_right _ hw
  omega

/-- Kept-Floor variant: price above `2^308 * Ceil * w` admits
    no bridge with `p ≤ 2^308`. -/
theorem no_bridge_price_le_308 (p Ceil w : ℕ)
    (hprice : 2 ^ 308 * Ceil * w < p)
    (hCeil : 1 ≤ Ceil) (hw : 1 ≤ w) :
    ¬ p ≤ 2 ^ 308 := by
  intro hp
  have h1 : 2 ^ 308 ≤ 2 ^ 308 * Ceil :=
    Nat.le_mul_of_pos_right _ hCeil
  have h2 : 2 ^ 308 * Ceil ≤ 2 ^ 308 * Ceil * w :=
    Nat.le_mul_of_pos_right _ hw
  omega

#print axioms block_not_live
#print axioms weight_gt
#print axioms no_bridge_price_le

end CollatzConjecture.Row314BlockMemberObstruction
