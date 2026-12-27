import Collatz.Community.Ledger.ActualMixedParentClosure
import Collatz.Community.Ledger.MixedAlternativeDonors
namespace CollatzConjecture.MixedAlternativePurchase
open Function MixedNamedEvenHelper MersenneFiveWords TriplingNineStackedThree EvenCoverActualParent
open MixedAlternativeDonors (index)
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

theorem closes {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*index u))) :
    P (B (9*index u)) ↔ P (9*B (9*index u)-1) := by
  obtain ⟨k,e⟩:=coordinate (index u)
  have src : B (9*index u)=base k-12 := by unfold B;rw [e]
  apply (MixedAlternativeDonors.pair inv (TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv)) (index u) k e ?_).mpr
    (MixedAlternativeDonors.hit inv u)
  intro f mem
  have full : f∈gates := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> simp [gates]
  obtain ⟨r,p,unit,sm⟩:=tariff k f full
  apply below _ p unit
  rw [src,MersenneAdjacentPrice.exact_fee r,MersenneAdjacentPrice.exact_fee (source_fee_row k)];omega

theorem distinct (u w : ℕ) :
    B (9*index u)≠B (9*MixedOriginalWallPurchase.index w) := by
  have a1 : a (9*index u)≥4 := by unfold index a;omega
  have a2 : a (9*MixedOriginalWallPurchase.index w)≥4 := by
    unfold MixedOriginalWallPurchase.index a;omega
  have p1:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) a1
  have p2:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) a2
  intro clash
  unfold B at clash
  have eqn : (2:ℕ)^(a (9*index u))=2^(a (9*MixedOriginalWallPurchase.index w)) := by omega
  have same:=Nat.pow_right_injective (by decide : 2≤(2:ℕ)) eqn
  unfold a index MixedOriginalWallPurchase.index at same;omega

#print axioms closes
#print axioms distinct
end CollatzConjecture.MixedAlternativePurchase
