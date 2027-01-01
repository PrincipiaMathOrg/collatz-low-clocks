import Collatz.Community.Ledger.Row314OrientedTransfers
import Collatz.Community.Ledger.Row314WideContacts

namespace CollatzConjecture.Row314TransferComponents

open Row314H2PortBank (Link)
open Row314OrientedBook (Eligible)
open Row314TariffBottom (parent Goal)
open Row314BuyerFootprints (weight)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OrientedTransfers (Available Closed Sources)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048

theorem refl (x : ℕ) : Link x x := Or.inl ⟨RebookedCrossedOverlap.refl _,RebookedCrossedOverlap.refl _⟩

theorem symm {x y : ℕ} : Link x y → Link y x := by
  rintro (⟨a,b⟩ | ⟨a,b⟩)
  · exact Or.inl ⟨RebookedCrossedOverlap.symm a,RebookedCrossedOverlap.symm b⟩
  exact Or.inr ⟨RebookedCrossedOverlap.symm b,RebookedCrossedOverlap.symm a⟩

theorem trans {x y z : ℕ} : Link x y → Link y z → Link x z := by
  rintro (⟨a,b⟩ | ⟨a,b⟩) (⟨c,d⟩ | ⟨c,d⟩)
  · exact Or.inl ⟨RebookedCrossedOverlap.trans a c,RebookedCrossedOverlap.trans b d⟩
  · exact Or.inr ⟨RebookedCrossedOverlap.trans a c,RebookedCrossedOverlap.trans b d⟩
  · exact Or.inr ⟨RebookedCrossedOverlap.trans a d,RebookedCrossedOverlap.trans b c⟩
  exact Or.inl ⟨RebookedCrossedOverlap.trans a d,RebookedCrossedOverlap.trans b c⟩

/-- Orbit pairs that differ only by exchanging arms represent the same comparison. -/
def Representative (L x : ℕ) : Prop :=
  Eligible x ∧ ∀ y, Eligible y → Link x y → weight L x ≤ weight L y

theorem unique {L x y : ℕ} (hx : Representative L x) (hy : Representative L y) (xy : Link x y) : x=y :=
  Row314OrientedBook.weight_injective _ L hx.1 hy.1 (Nat.le_antisymm (hx.2 _ hy.1 xy) (hy.2 _ hx.1 (symm xy)))

theorem exists_unique (L : ℕ) {x : ℕ} (hx : Eligible x) :
    ∃! y, Link x y ∧ Representative L y := by
  classical
  let S (w : ℕ) := ∃ y, Eligible y ∧ Link x y ∧ weight L y=w
  have has : ∃ w, S w := ⟨weight L x,x,hx,refl x,rfl⟩
  obtain ⟨y,ey,xy,price⟩ := Nat.find_spec has
  have rep : Representative L y := by
    refine ⟨ey,?_⟩
    intro z ez yz
    rw [price]
    exact Nat.find_min' has ⟨z,ez,trans xy yz,rfl⟩
  exact ⟨y,⟨xy,rep⟩,fun z ⟨xz,rz⟩ => unique rz rep (trans (symm xz) xy)⟩

theorem of_unclosed {L h : ℕ} (ok : Eligible (parent h)) (gap : ¬Closed L h) : Representative L (parent h) := by
  refine ⟨ok,?_⟩
  intro y ey link
  by_contra! lower
  have src : 0<y ∧ y%9=1 := by rcases ey with y | ⟨y,_⟩ <;> omega
  exact gap (.link link (.smaller src.1 src.2 lower))

theorem at_most_one {L h k : ℕ} (h₁ : Eligible (parent h)) (h₂ : Eligible (parent k))
    (open₁ : ¬Closed L h) (open₂ : ¬Closed L k) (same : Link (parent h) (parent k)) : h=k := by
  have e := unique (of_unclosed h₁ open₁) (of_unclosed h₂ open₂) same
  unfold parent at e
  omega

def HeightOne (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%2=0 → Shield (parent h) → Row314BuyerTransfers.Guard L h → Representative L (parent h) →
    ¬Row314Cell28ThreeGates.Whole h → ¬Closed L h → Goal (weight L) P h

def HeightTwo (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%8=7 → Sources L h → Row314BuyerTransfers.Guard L h → Representative L (parent h) →
    ¬Row314H2Port.Replayed h → ¬Row314Cell28FloorCover.Covered h → ¬Closed L h → Goal (weight L) P h

theorem callbacks (L : ℕ) (P : ℕ → Prop) :
    (Row314OrientedTransfers.HeightOne L P ∧ Row314OrientedTransfers.HeightTwo L P) ↔ HeightOne L P ∧ HeightTwo L P := by
  constructor
  · rintro ⟨one,two⟩
    exact ⟨fun h e s g _ => one h e s g,fun h f s g _ => two h f s g⟩
  rintro ⟨one,two⟩
  constructor
  · intro h e s g cut gap
    have ok : Eligible (parent h) := Or.inl (by unfold parent; omega)
    exact one h e s g (of_unclosed ok gap) cut gap
  intro h f s g old other gap
  have special := g.1
  have ok : Eligible (parent h) := Or.inr ⟨by unfold parent; omega,by unfold Row314OwnThreeFourFive.Raised parent; omega⟩
  exact two h f s g (of_unclosed ok gap) old other gap

theorem open_steps_iff_representatives {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ HeightOne L ReachesOne ∧ HeightTwo L ReachesOne :=
  (Row314OrientedTransfers.open_steps_iff_callbacks big).trans (callbacks L ReachesOne)

theorem collatz_of_representatives {L : ℕ} (big : 2^77<L)
    (one : HeightOne L ReachesOne) (two : HeightTwo L ReachesOne) :
    ∀ n : ℕ, 0<n → ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨cycles,bounded⟩ := (open_steps_iff_representatives big).2 ⟨one,two⟩
  exact collatz_of_open_steps cycles bounded

#print axioms exists_unique
#print axioms at_most_one
#print axioms open_steps_iff_representatives
#print axioms collatz_of_representatives
end CollatzConjecture.Row314TransferComponents
