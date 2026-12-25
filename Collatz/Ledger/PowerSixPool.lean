import Collatz.Ledger.PowerSixRedirect

/-!
# Carry all prices to their destinations

An address with several incoming reductions is charged the cheapest
original price. The winning incoming index lies in a bounded interval.
All prior units are still paid and the first missing unit is preserved.
-/
namespace CollatzConjecture.PowerSixPool
open PowerPairTransfer (Inv)
open PowerSixRedirect (Route)
open PowerSixTariff (price exact_price)
open Row314UnitCore (First minimum lift_to_unit)
set_option maxRecDepth 69000
set_option maxHeartbeats 90000000

variable {P : ℕ → Prop} {x y v u t m : ℕ} {r : Route}

def Offer (r : Route) (t m : ℕ) := ∃ x, x%2=1 ∧ r.dest x=t ∧ price x=m

theorem own (a : r.Fixed t) : Offer r t (price t) := ⟨t,a.1,a.2,rfl⟩

theorem exists_offer (a : r.Fixed t) : ∃ m, Offer r t m := ⟨_,own a⟩

noncomputable def fee (r : Route) (t : ℕ) : ℕ := by
  classical
  exact if a : r.Fixed t then Nat.find (exists_offer a) else 0

theorem issued (a : r.Fixed t) : Offer r t (fee r t) := by
  classical
  rw [fee,dite_eq_left a]
  exact Nat.find_spec (exists_offer a)

theorem lowest (a : r.Fixed t) (b : Offer r t m) : fee r t ≤ m := by
  classical
  rw [fee,dite_eq_left a]
  exact Nat.find_min' (exists_offer a) b

theorem kept (a : r.Fixed t) : fee r t ≤ price t := lowest a (own a)

theorem push (r : Route) (o : x%2=1) : fee r (r.dest x) ≤ price x :=
  lowest (r.fixed o) ⟨x,o,rfl,rfl⟩

theorem bounds (a : r.Fixed t) : 9*t+1 ≤ 2*fee r t ∧ fee r t ≤ 6*t+1 := by
  have b:=(kept a).trans (PowerSixTariff.ceiling _)
  obtain ⟨x,o,e,h⟩:=issued a
  have d:=r.down o
  have f:=PowerSixTariff.floor x
  omega

theorem bounded (a : r.Fixed t) :
    ∃ x, x%2=1 ∧ t ≤ x ∧ 9*x+1 ≤ 12*t+2 ∧ r.dest x=t ∧ price x=fee r t := by
  obtain ⟨x,o,e,h⟩:=issued a
  have d:=r.down o
  have f:=PowerSixTariff.floor x
  have b:=(bounds a).2
  exact ⟨x,o,by omega,by omega,e,h⟩

theorem quote (a : r.Fixed t) : fee r t=m ↔
    Offer r t m ∧ ∀ x, x%2=1 → t ≤ x → 9*x+1 ≤ 12*t+2 → r.dest x=t → m ≤ price x := by
  constructor
  · rintro rfl
    exact ⟨issued a,fun x o _ _ q => lowest a ⟨x,o,q,rfl⟩⟩
  rintro ⟨h,g⟩
  obtain ⟨x,o,d,w,q,e⟩:=bounded a
  exact le_antisymm (lowest a h) ((g x o d w q).trans_eq e)

theorem injective (a : r.Fixed u) (b : r.Fixed v) (z : fee r u=fee r v) : u=v := by
  obtain ⟨x,o,d,e⟩:=issued a
  obtain ⟨y,g,t,f⟩:=issued b
  have c:=PowerSixTariff.injective (e.trans (z.trans f.symm))
  rw [← d,← t,c]

theorem unit (a : r.Fixed t) : 0 < fee r t ∧ fee r t%3≠0 := by
  obtain ⟨x,_,_,e⟩:=issued a
  rw [← e]
  exact ⟨PowerSixTariff.positive _,PowerSixTariff.unit _⟩

theorem label (inv : Inv P) (a : r.Fixed t) : P (fee r t) ↔ P (6*t+1) := by
  obtain ⟨x,o,d,e⟩:=issued a
  rw [← e,← d]
  exact (PowerSixTariff.label inv x).trans (r.same inv o).symm

theorem charge (inv : Inv P) (f : First P (price u)) (o : u%2=1) (r : Route) :
    fee r (r.dest u)=price u := by
  have a:=r.fixed o
  have b:=push r o
  by_contra z
  have l:=(label inv a).trans ((r.same inv o).trans (PowerSixTariff.label inv u).symm)
  exact f.differs (l.symm.trans (f.prior _ (unit a).1 (unit a).2 (lt_of_le_of_ne b z)))

theorem exact_fee (inv : Inv P) (f : First P m) (r : Route) :
    ∃! t, r.Fixed t ∧ fee r t=m := by
  obtain ⟨u,⟨o,e⟩,_⟩:=exact_price inv f
  subst m
  have a:=r.fixed o.1
  have h:=charge inv f o.1 r
  exact ⟨_,⟨a,h⟩,fun _ q => injective q.1 a (q.2.trans h.symm)⟩

def Lower (r : Route) (P : ℕ → Prop) (t : ℕ) :=
  ∀ y, r.Fixed y → fee r y < fee r t → (P y ↔ P (6*y+1))

def Units (P : ℕ → Prop) (m : ℕ) :=
  ∀ z, 0 < z → z%3≠0 → z < m → (P z ↔ P 1)

theorem start (inv : Inv P) (a : r.Fixed t) (e : Units P (fee r t)) : P t ↔ P 1 := by
  have o:=a.1
  obtain ⟨z,p,q,g,h⟩:=lift_to_unit inv (x:=t) (by omega)
  have b:=(bounds a).1
  exact h.trans (e z p q (by omega))

theorem lower_iff (inv : Inv P) (r : Route) (t : ℕ) :
    Lower r P t ↔ Units P (fee r t) := by
  constructor
  · intro l z p q g
    by_contra f
    obtain ⟨m,b,h⟩:=minimum p q f
    obtain ⟨y,⟨a,e⟩,_⟩:=exact_fee inv h r
    subst m
    have w:=l y a (b.trans_lt g)
    exact h.differs ((label inv a).trans (w.symm.trans (start inv a h.prior)))
  intro e y a s
  have h : Units P (fee r y) := fun z p q g => e z p q (g.trans s)
  exact (start inv a h).trans ((e _ (unit a).1 (unit a).2 s).symm.trans (label inv a))

theorem interval (inv : Inv P) (a : r.Fixed t) (l : Lower r P t) (p : 0 < x)
    (b : x < 3*t) : P x ↔ P 1 := by
  obtain ⟨z,o,q,g,h⟩:=lift_to_unit inv p
  have w:=(bounds a).1
  exact h.trans ((lower_iff inv r t).mp l z o q (by omega))

#print axioms own
#print axioms exists_offer
#print axioms issued
#print axioms lowest
#print axioms kept
#print axioms push
#print axioms bounds
#print axioms bounded
#print axioms quote
#print axioms injective
#print axioms unit
#print axioms label
#print axioms charge
#print axioms exact_fee
#print axioms start
#print axioms lower_iff
#print axioms interval
end CollatzConjecture.PowerSixPool
