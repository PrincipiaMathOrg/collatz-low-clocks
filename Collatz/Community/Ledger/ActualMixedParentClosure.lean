import Collatz.Community.Ledger.MersenneAdjacentPrice
import Collatz.Community.Ledger.MixedOriginalWallPurchase
import Collatz.Community.Ledger.MixedLateActualWallet
namespace CollatzConjecture.ActualMixedParentClosure
open Function MixedNamedEvenHelper MersenneFiveWords TriplingNineStackedThree EvenCoverActualParent
open MixedOriginalWallPurchase (index block)
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

theorem paired {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*s))) :
    (P (B (9*s)) ↔ P (9*B (9*s)-1)) ↔
    (P (27*2^(a (9*s)-5)-17) ↔ P (729*2^(a (9*s)-9)-17)) := by
  obtain ⟨k,e⟩:=coordinate s
  have src : B (9*s)=base k-12 := by unfold B;rw [e]
  have pay (x : ℕ) (row : normal x) (pos : 0<x) (phase : x%9=1) (small : x<base k-12) :
      P x ↔ P (9*x-1) := by
    apply below _ pos phase
    rw [src,MersenneAdjacentPrice.exact_fee row,MersenneAdjacentPrice.exact_fee (source_fee_row k)];omega
  obtain ⟨r,p,m,h⟩:=tariff k L0 (by simp [gates])
  obtain ⟨r2,p2,m2,h2⟩:=MixedParentTwoDonors.donor_fee_row k
  exact MixedParentTwoDonors.pair inv (TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv)) s k e (pay _ r p m h) (pay _ r2 p2 m2 h2)

theorem closes {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*index u))) :
    P (B (9*index u)) ↔ P (9*B (9*index u)-1) :=
  (paired inv (index u) below).mpr (MixedOriginalWallPurchase.hit inv u)

def oldIndex (u : ℕ) := 1666+9216*u

theorem original (u : ℕ) : B (9*index u)=MixedLateSquare.source (oldIndex u) ∧
    MixedLateSquare.grade (oldIndex u)=block u := by
  rw [(MixedLateSquare.origin _).2]
  constructor
  · unfold B CommonRankMixedCentre.B
    rw [show a (9*index u)=CommonRankMixedCentre.a (oldIndex u) by
      unfold a index CommonRankMixedCentre.a oldIndex;omega]
  · unfold oldIndex MixedLateSquare.grade block;omega

/-- On the actual mixed wall the literal clock test can fail with any
prescribed padding even though two affordable bottom receipts prove Q(B). -/
theorem wall {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u R : ℕ)
    (fit : 24*R+192≤block u)
    (below : TriplingAgreementBelowWith W P (B (9*index u))) :
    ¬MixedLateActualWallet.witness (B (9*index u)) (MixedLateSquare.exponent (oldIndex u)+R) ∧
    (P (B (9*index u)) ↔ P (9*B (9*index u)-1)) := by
  refine ⟨?_,closes inv u below⟩
  rw [(original u).1]
  apply MixedLateActualWallet.fails
  rwa [(original u).2]
#print axioms closes
#print axioms wall
end CollatzConjecture.ActualMixedParentClosure
