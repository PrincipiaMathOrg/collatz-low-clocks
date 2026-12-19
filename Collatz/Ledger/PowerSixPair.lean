import Collatz.Ledger.PowerSixQuote

/-!
# The two orders at a common outer caller

Use both least comparisons for the very same invariant label. Earlier
guards are used at their own indices. A change of order can occur only
in the last quarter, to a discounted value in 23 modulo 36.
-/
namespace CollatzConjecture.PowerSixPair
open PowerPairTransfer (Inv)
open Row314UnitCore (First minimum lift_to_unit)
open PowerSixOrbit (Primitive)
open PowerSixTariff (price issued ceiling positive unit label exact_price)
open PowerSixGraph (Funds Meet meet)
open PowerSixSingle (Screen)
open PowerWindowCenter (moved)
open PowerHitMoment (Quick)
set_option maxRecDepth 64000
set_option maxHeartbeats 90000000

variable {P : ℕ → Prop} {u v x y m b k h : ℕ}

def Lower (P : ℕ → Prop) (u : ℕ) := ∀ v, Primitive v → price v < price u →
    (P v ↔ P (6*v+1))

def Fixed (m h x : ℕ) :=
  ¬Quick 2 x ∧ (∀ i ≤ h, m ≤ shortcutStep^[i] x) ∧
    ∀ y, 0 < y → y%3≠0 → y < m → ¬Meet h x y

structure Pair (P : ℕ → Prop) (b k : ℕ) (H : ℕ → ℕ) (v u : ℕ) : Prop where
  ordinary : PowerSixOrder.Below P v
  screened : Screen b k (H v) v
  primitive : Primitive u
  lower : Lower P u
  guard : b < k*price u
  band : 3*u < 4*v
  order : v ≤ u
  change : v=u ∨ (price u < price v ∧ price u%36=23 ∧ price u < 6*u+1)
  first : Fixed (price u) (H v) (6*v+1)
  second : Fixed (price u) (H u) (6*u+1)
  entry : Fixed (price u) (H u) (price u)

theorem start (inv : Inv P) (f : First P (price u)) (p : Primitive u) :
    P u ↔ P 1 := by
  have o:=p.1
  obtain ⟨z,q,r,g,t⟩:=lift_to_unit inv (show 0 < u by omega)
  have b:=PowerSixTariff.floor u
  exact t.trans (f.prior z q r (by omega))

theorem units (inv : Inv P) (l : Lower P u) (p : 0 < x) (r : x%3≠0)
    (small : x < price u) : P x ↔ P 1 := by
  by_contra n
  obtain ⟨m,t,f⟩:=minimum p r n
  obtain ⟨v,⟨o,e⟩,_⟩:=exact_price inv f
  subst m
  have a:=l v o (t.trans_lt small)
  exact f.differs ((label inv v).trans (a.symm.trans (start inv f o)))

theorem interval (inv : Inv P) (l : Lower P u) (p : 0 < x)
    (small : x < 3*u) : P x ↔ P 1 := by
  obtain ⟨z,q,r,g,t⟩:=lift_to_unit inv p
  have b:=PowerSixTariff.floor u
  exact t.trans (units inv l q r (by omega))

theorem lower (inv : Inv P) (f : First P (price u)) : Lower P u := by
  intro v o g
  have a:=f.prior _ (positive v) (unit v) g
  have r:=o.1
  obtain ⟨z,p,q,h,t⟩:=lift_to_unit inv (show 0 < v by omega)
  have b:=PowerSixTariff.floor v
  exact (t.trans (f.prior _ p q (by omega))).trans (a.symm.trans (label inv v))

theorem least (inv : Inv P) (one : P 1) (f : First P (price u)) (o : Primitive u) :
    ∃ v, v ≤ u ∧ v%2=1 ∧ PowerSixOrder.Below P v ∧
      3*u < 4*v ∧ price u ≤ price v ∧ ¬P (6*v+1) := by
  classical
  have n : ¬P (6*u+1) := fun e => f.differs (iff_of_true ((label inv _).mpr e) one)
  have q : ∃ j, j%2=1 ∧ ¬P (6*j+1) := ⟨u,o.1,n⟩
  have t:=Nat.find_min' q (show u%2=1 ∧ ¬P (6*u+1) from ⟨o.1,n⟩)
  obtain ⟨a,d⟩:=Nat.find_spec q
  have l:=lower inv f
  have w : price u ≤ price (Nat.find q) := by
    by_contra! c
    exact d ((label inv _).mp ((f.prior _ (positive _) (unit _) c).mpr one))
  have r:=ceiling (Nat.find q)
  have b:=PowerSixTariff.floor u
  have j0:=o.1
  have j1 : 3*u ≤ 4*Nat.find q := by omega
  refine ⟨Nat.find q,t,a,?_,by omega,w,d⟩
  intro i j g
  have y:=(interval inv l (x:=i) (by omega) (by omega)).mpr one
  refine iff_of_true y ?_
  by_contra u
  exact Nat.find_min q g ⟨j,u⟩

theorem fixed (inv : Inv P) (one : P 1) (f : First P m) (r : x%3≠0)
    (p : x < 2*m) (n : ¬P x) : Fixed m h x := by
  have s (i : ℕ) : m ≤ shortcutStep^[i] x := by
    by_contra! z
    apply n
    apply (moved inv _ i).mpr
    exact (f.prior _ (PowerHitMoment.pos (by omega) i) (PowerSixFunds.forever r i) z).mpr one
  refine ⟨?_,fun i _ => s i,?_⟩
  · rintro ⟨i,z,e,_,w,_⟩
    have a:=s i
    rw [e] at a
    omega
  intro y t d v g
  exact n ((meet inv g).mpr ((f.prior y t d v).mpr one))

theorem forced (inv : Inv P) (one : P 1) (w : Funds P b k) (f : First P m)
    (H : ℕ → ℕ) : ∃ v u, price u=m ∧ Pair P b k H v u ∧ ¬P (6*v+1) ∧ ¬P (6*u+1) := by
  obtain ⟨u,⟨o,e⟩,_⟩:=exact_price inv f
  subst m
  obtain ⟨v,t,a,l,g,s,n⟩:=least inv one f o
  have q : ¬P (price u) := fun z => f.differs (iff_of_true z one)
  have r : ¬P (6*u+1) := fun z => q ((label inv u).mpr z)
  have j:=PowerSixTariff.floor u
  have p:=o.1
  refine ⟨v,u,rfl,⟨l,PowerSixSingle.screen inv one w l a n,o,lower inv f,
    w _ (positive _) q,g,t,?_,fixed inv one f (by omega) (by omega) n,
    fixed inv one f (by omega) (by omega) r,
    fixed inv one f (unit _) (by omega) q⟩,n,r⟩
  by_cases z : v=u
  · exact .inl z
  have b:=ceiling v
  have c : price u≠price v := fun eq => z (PowerSixTariff.injective eq.symm)
  rcases issued u with d|⟨d,_,_⟩
  · omega
  exact .inr ⟨by omega,d,by omega⟩

#print axioms start
#print axioms units
#print axioms interval
#print axioms lower
#print axioms least
#print axioms fixed
#print axioms forced
end CollatzConjecture.PowerSixPair
