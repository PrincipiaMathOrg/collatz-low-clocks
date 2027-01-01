import Collatz.Ledger.PowerSixOrbit

/-!
# The price of a primitive sixfold comparison

A first unit failure is 7 mod 12 or 23 mod 36. In the second case
there is a cheaper representative of the same label at the primitive
comparison. Price each comparison at its least such value. All offers
are arithmetic, independent of the truth of any orbit assertion.
-/
namespace CollatzConjecture.PowerSixTariff
open PowerPairTransfer (Inv)
open PowerSixOrbit (Primitive core middle early)
open Row314UnitCore (First)
set_option maxRecDepth 65000
set_option maxHeartbeats 92000000

variable {P : ℕ → Prop} {m u v x y : ℕ}

def index (m : ℕ) := (2*m-1)/9

def Offer (u m : ℕ) :=
  m=6*u+1 ∨ (m%36=23 ∧ PowerSixOrbit.head (middle (index m))%4=1 ∧ core (index m)=u)

instance (u m : ℕ) : Decidable (Offer u m) := by unfold Offer;infer_instance

theorem exists_offer (u : ℕ) : ∃ m, Offer u m := ⟨6*u+1,.inl rfl⟩

noncomputable def price (u : ℕ) := Nat.find (exists_offer u)

theorem issued (u : ℕ) : Offer u (price u) := Nat.find_spec (exists_offer u)

theorem lowest (h : Offer u m) : price u ≤ m := Nat.find_min' (exists_offer u) h

theorem ceiling (u : ℕ) : price u ≤ 6*u+1 := lowest (.inl rfl)

theorem decode (r : m%36=23) : index m%8=5 ∧ m=early (index m) := by
  unfold early index
  constructor <;> omega

theorem special (s : v%8=5) : (early v)%36=23 ∧ index (early v)=v := by
  unfold index early
  constructor <;> omega

theorem floor (u : ℕ) : 9*u+1 ≤ 2*price u := by
  rcases issued u with e|⟨r,_,g⟩
  · omega
  have p:=(decode r).1
  have b:=(PowerSixOrbit.base (u:=index (price u)) (by omega)).2
  unfold index at b g
  omega

theorem unit (u : ℕ) : price u%3≠0 := by
  rcases issued u with e|⟨r,_,_⟩ <;> omega

theorem positive (u : ℕ) : 0 < price u := by have:=unit u;omega

theorem injective : Function.Injective price := by
  intro u v eq
  have a:=issued u
  rw [eq] at a
  rcases a with e|⟨r,_,y⟩ <;> rcases issued v with d|⟨s,_,z⟩ <;> omega

theorem label (inv : Inv P) (u : ℕ) : P (price u) ↔ P (6*u+1) := by
  rcases issued u with e|⟨r,h,g⟩
  · rw [e]
  obtain ⟨a,b⟩:=decode r
  have s : index (price u)%2=1 := by omega
  have w:=((PowerSixOrbit.earlier inv s).symm.trans
    (PowerSixOrbit.right inv s h)).trans (PowerSixOrbit.value inv _).symm
  rwa [g,← b] at w

theorem discount (q : v%8=5) (h : PowerSixOrbit.head (middle v)%4=1) :
    price (core v) ≤ early v := by
  obtain ⟨a,b⟩:=special q
  apply lowest
  right
  rw [b]
  exact ⟨a,h,rfl⟩

theorem charge (inv : Inv P) (f : First P m) :
    ∃ u, Primitive u ∧ price u ≤ m ∧ (P (6*u+1) ↔ P m) := by
  rcases PowerSixOrbit.choices inv f with g|g
  · obtain ⟨v,rfl⟩ : ∃ v, m=6*v+1 := ⟨m/6,by omega⟩
    obtain ⟨o,b⟩:=PowerSixOrbit.base (u:=v) (by omega)
    refine ⟨core v,o,(ceiling _).trans (by omega),PowerSixOrbit.value inv v⟩
  obtain ⟨q,b⟩:=decode g
  let v:=index m
  have s : v%2=1 := by unfold v;omega
  have t : First P (early v) := by unfold v; rwa [← b]
  have e:=PowerSixOrbit.mode inv t q
  refine ⟨core v,(PowerSixOrbit.base s).1,?_,?_⟩
  · exact (discount q e).trans b.ge
  exact (PowerSixOrbit.value inv v).trans
    (((PowerSixOrbit.right inv s e).symm.trans (PowerSixOrbit.earlier inv s)).trans
      (by unfold v; rw [← b]))

theorem exact_price (inv : Inv P) (f : First P m) :
    ∃! u, Primitive u ∧ price u=m := by
  obtain ⟨u,o,t,l⟩:=charge inv f
  have e : price u=m := by
    by_contra n
    exact f.differs (l.symm.trans ((label inv u).symm.trans
      (f.prior _ (positive _) (unit _) (lt_of_le_of_ne t n))))
  exact ⟨u,⟨o,e⟩,fun _ q => injective (q.2.trans e.symm)⟩

#print axioms issued
#print axioms lowest
#print axioms ceiling
#print axioms decode
#print axioms special
#print axioms floor
#print axioms unit
#print axioms positive
#print axioms injective
#print axioms label
#print axioms discount
#print axioms charge
#print axioms exact_price
end CollatzConjecture.PowerSixTariff
