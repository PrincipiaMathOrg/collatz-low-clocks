import Collatz.Ledger.PowerPairedGapSite

/-!
# The price test at the first odd omission

Kudeba supplies the existence of a meeting. Only four exponents
can possibly work for a direct dyadic suffix to S(m) in the initial
class. Three pass every price, and the fourth has a buyer test.
The general lemma also allows earlier proof obligations and moving
the clock arbitrarily on either arm.
-/
namespace CollatzConjecture.PowerPairedGaps
open PowerCofactorJoins (A B left right turn)
open PowerPairedContact (Frame Located Remaining Contact)
open PowerPairedThird (Tree inv early minfail)
open PowerPairedLists (Prices Cross Goal)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Anchor Balance)
open PowerPhaseBoundary (Demand)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerInterior (Residual)
open PowerLeftRay (iterate)
open PowerTradedPrice (factor)
open Row314CriticalTransfer (Inv)

set_option maxHeartbeats 650000
set_option maxRecDepth 64000

variable {s : Data} {k p n x q i j : ℕ}

theorem U.start (u : U s) : s.m%2=1 ∧ s.G s.m ∧ ¬s.P ((3*s.m+1)/2) := by
  have b:=u.anchor.price.shape.bits
  have a : s.m%2=1 := by omega
  exact ⟨a,.inl (.inr (.inr (.inl rfl))),fun z =>
    u.frame.first.missing ((PowerSixShort.turn u.frame.inv a (by omega)).mpr z)⟩

theorem U.enter (u : U s) (r : Land ((3*s.m+1)/2) k p) :
    Arrives s p := by
  have a:=u.start.1
  refine ⟨s.m,u.start.2.1,1,k+63,?_⟩
  rw [r.hit,Function.iterate_one,shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]

/-- Choose the least direct suffix, then the least ordinary contact
    over all goals, with no a priori bound on either ordinary clock. -/
theorem U.least_contact (u : U s) :
    ∃ k p q, Land ((3*s.m+1)/2) k p ∧
      (∀ i v, Land ((3*s.m+1)/2) i v → k ≤ i ∧ p≤v) ∧
      0<q ∧ q≤p ∧ Arrives s q ∧ ∀ z, 0<z → Arrives s z → q≤z := by
  classical
  have o:=u.start.1
  obtain ⟨k,p,r,t⟩:=least (x:=(3*s.m+1)/2) (by omega)
  have a : ∃ q, 0<q ∧ Arrives s q := ⟨p,r.pos,u.enter r⟩
  have b:=Nat.find_spec a
  exact ⟨k,p,Nat.find a,r,t,b.1,Nat.find_min' a ⟨r.pos,u.enter r⟩,b.2,
    fun z h e => Nat.find_min' a ⟨h,e⟩⟩

/-- A paid incoming suffix to any point sharing a clock with a rejected
    label forces the exact pinned comparison, even off the goal list. -/
theorem U.expand (u : U s) (a : ¬s.P n)
    (r : shortcutStep^[i] x=shortcutStep^[j] n) (z : Land x k p)
    (c : s.C p) : k≤26 ∧ ∃ q, q≤p ∧ Pinned s q := by
  have b : ¬s.P x := fun h => a ((Common.labels ⟨i,j,r⟩ u.frame.inv).mp h)
  have t : 0<x := by
    by_contra! no
    unfold Land at z
    rw [show x=0 by omega,mul_zero] at z
    omega
  have d:=le_of_not_gt (fun g => b (u.frame.first.earlier x t g))
  exact ⟨z.ceiling c d,u.from_bad b z c⟩

theorem U.suffix (u : U s) (o : s.G n)
    (r : shortcutStep^[i] x=shortcutStep^[j] n) (z : Land x k p)
    (c : 2^63*p≤74016*s.m) : Affordable s :=
  u.pinned_iff.mpr (by
    obtain ⟨_,q,_,g⟩:=u.expand (u.bad o) r z (Price.scale u.frame z.pos c)
    exact ⟨q,g⟩)

theorem U.direct (u : U s) (r : Land ((3*s.m+1)/2) k p)
    (h : k≤19 ∨ (k≤21 ∧ ∀ v, 0<v → s.d=right v → 1025≤factor v)) :
    Affordable s := by
  have o:=u.start.1
  exact ⟨p,u.enter r,r.first u.frame (by omega) h⟩

theorem U.four (u : U s) (t : s.m%3=0)
    (r : Land ((3*s.m+1)/2) k p) (c : s.C p) : k=3 ∨ k=9 ∨ k=15 ∨ k=21 := by
  have b:=u.start.1
  have a:=r.trit (m:=s.m) (by omega) t
  have d:=r.ceiling c (by omega)
  omega

theorem U.dvd (u : U s)
    (h : k≤19 ∨ (k≤21 ∧ ∀ v, 0<v → s.d=right v → 1025≤factor v))
    (a : 3^42 ∣ 2^k*((3*s.m+1)/2)+5) : Affordable s := by
  obtain ⟨p,g⟩:=a
  exact u.direct (p:=p) (k:=k) g h

theorem U.trit (u : U s)
    (h : 3^42 ∣ 2^3*((3*s.m+1)/2)+5 ∨ 3^42 ∣ 2^9*((3*s.m+1)/2)+5 ∨
      3^42 ∣ 2^15*((3*s.m+1)/2)+5 ∨
      (3^42 ∣ 2^21*((3*s.m+1)/2)+5 ∧ ∀ v, 0<v → s.d=right v → 1025≤factor v)) :
    Affordable s := by
  rcases h with r|r|r|⟨r,a⟩
  · exact u.dvd (k:=3) (.inl (by decide)) r
  · exact u.dvd (k:=9) (.inl (by decide)) r
  · exact u.dvd (k:=15) (.inl (by decide)) r
  exact u.dvd (k:=21) (.inr ⟨le_rfl,a⟩) r

/-- A locked failure of Gap A has to violate the true budget, even
    after choosing an optimal direct suffix separately at each clock. -/
theorem U.avoid (u : U s) (no : ¬Affordable s) (a : ¬s.P n)
    (r : Common x n) (o : ¬3 ∣ x) :
    ∃ k p, Land x k p ∧ (∀ i v, Land x i v → k ≤ i ∧ p≤v) ∧
      74016*s.m<2^63*p ∧ (s.m<2^40*p ∨
        ∃ v, 0<v ∧ s.d=right v ∧ 4608*factor v*v≤p) := by
  obtain ⟨k,p,g,h⟩:=least o
  have b : ¬s.P x := fun y => a ((r.labels u.frame.inv).mp y)
  have t : ¬s.C p := fun c => no (u.affordable_iff.mpr
    ⟨p,c,fun y => b ((g.labels u.frame.inv).mp y)⟩)
  refine ⟨k,p,g,h,lt_of_not_ge (fun z => t (Price.scale u.frame g.pos z)),?_⟩
  by_cases c : s.m<2^40*p
  · exact .inl c
  right
  by_contra! bad
  exact t ⟨g.pos,by omega,fun v y z => bad v y z⟩

#print axioms U.start
#print axioms U.enter
#print axioms U.least_contact
#print axioms U.expand
#print axioms U.suffix
#print axioms U.direct
#print axioms U.four
#print axioms U.dvd
#print axioms U.trit
#print axioms U.avoid
end CollatzConjecture.PowerPairedGaps
