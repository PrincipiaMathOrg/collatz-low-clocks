import Collatz.Ledger.PowerAdjacentRoom

/-!
# Every separating predicate has exactly the same first omission

Its value is the least of the three reverse cores. The restricted
label may have a different first omission from the old label. We
do not identify those two numbers.
-/
namespace CollatzConjecture.PowerAdjacentRoom
open PowerAdjacentWalk (In Zone)
open PowerAdjacentRules (Slot src dst core Gap rule split_core separated unique_gap least)
open PowerJointCut (Maps Sep Ends)
open PowerSixBand (First first)
open PowerTriplingBand (at_first Shape)
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000

def Six (d b a y x z : ℕ) (t : Slot → ℕ) :=
  ∀ r, Ends (Strict d b x z t) a y (test r) (t r)

def Minimum (t : Slot → ℕ) (m : ℕ) :=
  (∃ u, core (t (u,false))=m) ∧ ∀ u, m ≤ core (t (u,false))

structure Positions (t : Slot → ℕ) (m : ℕ) : Prop where
  high : 7 ≤ m
  shape : Shape m
  mark : Minimum t m
  disjoint : Function.Injective t
  valid : ∀ r, In r.1 (t r)
  cap : ∀ r, 4*t r ≤ (rule r).cap*m+1
  forward : ∀ u, m ≤ 3*core (t (u,true))
  inverse : ∀ u, core (t (u,false))%3=2 → 3*m+1 ≤ 2*core (t (u,false))

variable {d b a y x z m n : ℕ} {P : ℕ → Prop} {t : Slot → ℕ} {r : Slot}

theorem Minimum.le (h : Minimum t m) (k : Minimum t n) : m ≤ n := by
  obtain ⟨u,rfl⟩:=k.1
  exact h.2 u

theorem Six.gap (s : Six d b a y x z t) (p : Strict d b x z t P)
    (e : P a) (f : ¬P y) (r : Slot) : Gap P r (t r) :=
  (s r).gap p e f

theorem Six.positions (s : Six d b a y x z t) (p : Strict d b x z t P)
    (e : P a) (f : ¬P y) (h : First P m) : Positions t m := by
  have g:=s.gap p e f
  have i:=p.1.inv
  have rev : ∀ u, ¬P (core (t (u,false))) := by
    intro u
    have k:=g (u,false)
    exact fun b => k.2.2 ((PowerAdjacentRules.adjacent i (PowerAdjacentRules.nine k.1)).1.mpr b)
  have hi:=PowerTriplingBand.large i h
  refine ⟨hi,(at_first i h).toShape,⟨?_,?_⟩,?_,fun r => (g r).1,
    fun r => PowerAdjacentRules.cost i h (prior p r),?_,?_⟩
  · obtain ⟨u,v,c,k,l⟩:=least i h
    have a₀:=unique_gap (g (u,false)) (prior p (u,false)) k l
    exact ⟨u,by rw [a₀,c]⟩
  · intro u
    have b:=split_core (g (u,false)).1
    exact le_of_not_gt fun l => rev u (h.earlier _ (by omega) l)
  · intro r v eq
    have b:=g r
    rw [eq] at b
    exact separated b (g v)
  · intro u
    have k:=g (u,true)
    have b:=split_core k.1
    have j:=PowerAdjacentRules.adjacent i (PowerAdjacentRules.nine k.1)
    exact le_of_not_gt fun l => k.2.2 (j.2.mpr (h.earlier _ (by omega) l))
  intro u w
  have b:=split_core (g (u,false)).1
  have j:=PowerSixShort.turn i (x:=(2*core (t (u,false))-1)/3)
    (y:=core (t (u,false))) (by omega) (by omega)
  exact le_of_not_gt fun l => rev u (j.mp (h.earlier _ (by omega) (by omega)))

theorem Six.first (s : Six d b a y x z t) (h : Minimum t m)
    (w : 0<y) (p : Strict d b x z t P) (e : P a) (f : ¬P y) : First P m := by
  obtain ⟨n,_,q⟩:=PowerSixBand.first p.1.one w f
  have k:=(s.positions p e f q).mark
  rwa [le_antisymm (h.le k) (k.le h)]

theorem home (s : Sep (Strict d b x z t) a y)
    (q : ∀ P, Strict d b x z t P → P a → ¬P y → ¬P n) :
    Path d b x z t n y := by
  classical
  obtain ⟨Q,r,u,v⟩:=s
  intro P p j
  by_contra w
  have g : PowerJointCut.Stable (Strict d b x z t) := (stable d b x z).room
  exact q _ (g.join _ _ p r) (.inr u) (fun e => e.elim w v) (.inl j)

/-- Strict finite walks at both ends of the five-term pattern. -/
structure Anchor (d b a y x z : ℕ) (t : Slot → ℕ) (m : ℕ) : Prop where
  price : Positions t m
  legs : Six d b a y x z t
  earlier : ∀ n, 0 < n → n < m → Path d b x z t a n
  lower : Path d b x z t a (2*m-1)
  prev : Path d b x z t a (3*m-1)
  paid : Path d b x z t a (3*m)
  last : Path d b x z t a (3*m+3)
  main : Path d b x z t m y
  upper : Path d b x z t (2*m+1) y
  first : Path d b x z t (3*m+1) y
  second : Path d b x z t (3*m+2) y

theorem anchor (s : Six d b a y x z t) (q : Sep (Strict d b x z t) a y) (w : 0<y) :
    ∃ m, Anchor d b a y x z t m ∧ First (Walk d b x z t a) m := by
  have p:=certify d b x z t a
  have e : Walk d b x z t a a := .base .seed
  have n : ¬Walk d b x z t a y := fun j => j.sound.blocked q
  obtain ⟨m,_,f⟩:=first p.1.one w n
  have l:=s.positions p e n f
  have r:=at_first p.1.inv f
  have g : ∀ {P}, Strict d b x z t P → P a → ¬P y → First P m :=
    fun p e n => s.first l.mark w p e n
  refine ⟨m,⟨l,s,fun u a₀ b₀ => (f.earlier u a₀ b₀).sound,r.lower.sound,
    r.prev.sound,r.paid.sound,r.last.sound,?_,?_,?_,?_⟩,f⟩
  · exact home q (fun _ h u v => (g h u v).missing)
  · exact home q (fun _ h u v => (at_first h.1.inv (g h u v)).upper)
  · exact home q (fun _ h u v => (at_first h.1.inv (g h u v)).first)
  exact home q (fun _ h u v => (at_first h.1.inv (g h u v)).second)

#print axioms Minimum.le
#print axioms Six.gap
#print axioms Six.positions
#print axioms Six.first
#print axioms home
#print axioms anchor
end CollatzConjecture.PowerAdjacentRoom
