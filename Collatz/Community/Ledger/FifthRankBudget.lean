import Collatz.Community.Ledger.FifthShieldTemplate
import Collatz.Community.Ledger.Original54CrossedRank
namespace CollatzConjecture.FifthRankBudget
open Function
open FifthShieldTemplate (b d)
open ThreeRow224Price (Live)
open Original54CrossedRank (Swapped)
set_option maxHeartbeats 2400000

theorem live (z : ℕ) : Live (b z) ∧ Live (d z) := by
  obtain ⟨_,_,_,br,dr,_⟩:=FifthShieldTemplate.source z
  have bl : b z=82+576*(b z/576) := by omega
  have dl : d z=82+576*(d z/576) := by omega
  exact ⟨bl.symm ▸ Original54HeightOneRank.live _,dl.symm ▸ Original54HeightOneRank.live _⟩

theorem weighted (L M z : ℕ) (p : ℕ→ℕ) (pos : 0<p (b z)) (ratio : p (d z)≤598*p (b z)) :
    Swapped (ThreeRow314Price.weight L p M) (b z) := by
  obtain ⟨_,_,_,br,dr,dp,one,cheap,_⟩:=FifthShieldTemplate.source z
  obtain ⟨sl,dl⟩:=live z
  refine ⟨d z,33,0,33,0,dp,one,?_,FifthShieldTemplate.upper z,FifthShieldTemplate.lower z⟩
  rw [ThreeRow314Price.at_open314 dl (by omega),ThreeRow314Price.at_open314 sl (by omega)]
  calc
    p (d z)*d z ≤ (598*p (b z))*d z := Nat.mul_le_mul_right _ ratio
    _ = p (b z)*(598*d z) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left cheap pos

theorem hosted (L z : ℕ) : Swapped (Row314OwnThreeFourFive.weight L) (b z) := by
  obtain ⟨_,_,_,br,dr,_⟩:=FifthShieldTemplate.source z
  have a:=Original54HeightOneRank.one_price (b z/576)
  have c:=Original54HeightOneRank.one_price (d z/576)
  rw [←show b z=82+576*(b z/576) by omega] at a
  rw [←show d z=82+576*(d z/576) by omega] at c
  apply weighted L Row314OwnThreeFourFive.ceiling z Row314OwnThreeFourFive.price
  · rw [a];decide
  · rw [a,c];decide

#print axioms live
#print axioms weighted
#print axioms hosted
end CollatzConjecture.FifthRankBudget
