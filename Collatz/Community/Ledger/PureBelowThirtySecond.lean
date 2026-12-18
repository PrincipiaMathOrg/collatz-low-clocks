import Collatz.Community.Ledger.PureBelowQuarterCatalogue

namespace CollatzConjecture.PureBelowThirtySecond
open TriplingNineStackedThree PureBelowQuarterCatalogue
open private physical from Collatz.Community.Ledger.PureBelowQuarterCatalogue

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def cell : Entry :=
  ⟨31009064694,282429536481,91060589578996,325358826026112,
    2769556322395,9895604649984,38,5,37,4,true,1⟩

theorem valid : Valid cell := by decide +kernel

theorem affineBounds (q : ℕ) : 0<donor cell q ∧ 32*donor cell q<parent cell q ∧
    1874*donor cell q<57*parent cell q ∧ 57*parent cell q<1875*donor cell q := by
  change 0 < 2769556322395 + 9895604649984*q ∧
    32*(2769556322395 + 9895604649984*q) < 91060589578996 + 325358826026112*q ∧
    1874*(2769556322395 + 9895604649984*q) < 57*(91060589578996 + 325358826026112*q) ∧
    57*(91060589578996 + 325358826026112*q) < 1875*(2769556322395 + 9895604649984*q)
  omega

def source (v : ℕ) : ℕ := 2^(812+66*(31009064694+282429536481*v))-12

theorem belowThirtySecond (v : ℕ) :
    ∃ q, source v=parent cell q ∧ 0<donor cell q ∧ 32*donor cell q<source v := by
  have flags := valid
  obtain ⟨small, initial, jump, _⟩ := flags
  obtain ⟨q,hq⟩ := physical small initial jump v
  change source v=parent cell q at hq
  obtain ⟨pos,small,_,_⟩ := affineBounds q
  exact ⟨q,hq,pos,by rwa [hq]⟩

theorem bothRanks (v : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    let B := source v
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchase valid inv v _ rfl

#print axioms affineBounds
#print axioms belowThirtySecond
#print axioms bothRanks
end CollatzConjecture.PureBelowThirtySecond
