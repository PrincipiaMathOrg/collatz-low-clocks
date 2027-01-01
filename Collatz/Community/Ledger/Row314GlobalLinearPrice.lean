-- Community port of Collatz/Ledger/Row314GlobalLinearPrice.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314PrepaidFrontier

namespace CollatzConjecture.Row314GlobalLinearPrice

open Row314BatchRetainedShield (stock K)
open Row314BatchShieldCrossed (cost)
open Row314PrepaidFrontier (old rank)
open ThreeRow224Closed (scale)
open ThreeRow303Closed (budget)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentPointed (fee)
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option exponentiation.threshold 8192
set_option maxRecDepth 30000

/-- A simultaneous linear price ceiling, including points outside all three
    physical bottom rows and every choice of Batch promotion. -/
theorem upper_price (extra : ℕ → Prop) (x : ℕ) : cost extra x ≤ 2^4096*x := by
  classical
  let base := TriplingNineStackedThree.weight 5*152
  have baseline : TriplingNineStackedThree.rank x ≤ base*x := by
    unfold TriplingNineStackedThree.rank
    split
    · exact Nat.mul_le_mul_right x ((rank_cap x).trans (Nat.le_mul_of_pos_right _ (by decide : 0<152)))
    · exact (Nat.mul_assoc ..).symm.le
  let s := ThreeLowPairRank.step budget
  let m := Row314TariffBottom.ceiling Row314FootRank.high
  have oldRow : ThreeRow303Closed.weight x ≤ (s*s*cap*base)*x := by
    have h := Nat.mul_le_mul (factor_bound budget x) ((cap_bound x).trans (Nat.mul_le_mul_left _ baseline))
    exact h.trans_eq (by simp only [Nat.mul_assoc,s])
  have row224 : Row224FourHeights.weight scale x ≤ scale^4*ThreeRow303Closed.weight x :=
    bound _ _ (fun w => Nat.pow_le_pow_right (by decide : 0<scale) (Row224FourHeights.grade_le w)) x
  have row314 : stock x ≤ m*Row224FourHeights.weight scale x :=
    ThreeRow314Price.weight_le tariff.bounded x
  calc cost extra x ≤ K*stock x := Row314BatchMixedPrice.ceiling extra x
       _ ≤ K*(m*(scale^4*((s*s*cap*base)*x))) :=
         Nat.mul_le_mul_left K (row314.trans (Nat.mul_le_mul_left m
           (row224.trans (Nat.mul_le_mul_left _ oldRow))))
       _ = (K*m*scale^4*(s*s*cap*base))*x := by ac_rfl
       _ ≤ 2^4096*x := Nat.mul_le_mul_right _ (by decide +kernel)

theorem old_price (x : ℕ) : old x≤2^4096*x := upper_price _ x

theorem rank_price (x : ℕ) : rank x≤2^4096*x :=
  (Row314PrepaidRank.le_old old x).trans (old_price x)

/-- A single price budget pays for the comparisons needed by the even cover.
    Its two endpoints can be any positive numbers within the physical cutoff. -/
theorem compare {W : ℕ → ℕ} {P : ℕ → Prop} {A N B x y : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fee : ∀ k, W (10+288*k)≤A*(10+288*k)) (pos : 0<A)
    (room : A*(196609*N)≤B)
    (below : ∀ c, 0<c → c%9=1 → W c<B → Q P c)
    (xp : 0<x) (xb : x≤N) (yp : 0<y) (yb : y≤N) : P x ↔ P y := by
  have all := EvenCoverCert.invariant_below_of_low0 inv N (fun k h =>
    below _ (by omega) (by omega) (((fee k).trans_lt (Nat.mul_lt_mul_of_pos_left h pos)).trans_le room))
  exact (all x xp xb).trans (all y yp yb).symm

#print axioms upper_price
#print axioms old_price
#print axioms rank_price
#print axioms compare
end CollatzConjecture.Row314GlobalLinearPrice
