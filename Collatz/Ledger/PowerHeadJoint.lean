import Collatz.Ledger.PowerHeadRank

/-!
# The physical home of the least unit, with the other ranks retained

At low price the ordinary and both priced indices coincide. At high
price, on a valid physical home, the ordinary numerical order on Q is
also available. Two classes avoid the old short exit entirely.
-/
namespace CollatzConjecture.PowerHeadJoint
open PowerPairTransfer (Inv)
open PowerFirstRay (Split First)
open PowerFirstCover (one at_one half gap Half Gap)
open PowerHeadRank (cost Due)
open PowerSixRouted (Reduced)
open PowerSixTariff (price index issued)
open PowerSixRedirect (route)
open PowerSixOrbit (Primitive)
open PowerSixAddress (gate)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 88000
set_option maxHeartbeats 136000000

variable {H : ℕ → ℕ} {P : ℕ → Prop} {n c s d b v t u y x : ℕ}

def Low (b v t u : ℕ) :=
  cost b=2*b-1 ∧ v=u ∧ t=u ∧ b=3*u+1 ∧ (b%9=7 → b%27=16)

def OnNine (b v t u : ℕ) :=
  b%9=1 → First id b ∧ b=gate u ∧ 3*u+1=4*b ∧
    ((b%144=10 ∧ u%192=13 ∧ t%162=11 ∧ 8*t<9*v) ∨
      ((b%72=28 ∨ b%72=64) ∧ u%16=5 ∧ t=u))

def High (b v t u : ℕ) :=
  cost b=6*b-1 ∧ OnNine b v t u

structure Bundle (H : ℕ → ℕ) (n c s d b v t u : ℕ) : Prop where
  previous : Reduced ReachesOne H n c s d v t u
  due : Due b
  equal : cost b=price u
  mode : Low b v t u ∨ High b v t u
  at_nine : b%9=1 → First cost b
  before : ∀ y, y%3=1 → Split y → y≠b → cost b < cost y
  earlier : ∀ P, PowerPairTransfer.Inv P → PowerSixOrder.Below P v
  paid : ∀ P, PowerPairTransfer.Inv P → PowerHeadRank.Units P (cost b)
  halves : ∀ i, Split (half i) → Half i v u
  gaps : ∀ j, Split (gap j) → Gap j v u

theorem low (r : Reduced ReachesOne H n c s d v t u) (a : b%6=4)
    (e : cost b=price u) (l : cost b=2*b-1) : Low b v t u := by
  have p : price u=6*u+1 := by
    rcases issued u with g|⟨g,_,_⟩
    · exact g
    omega
  have g:=r.previous.pair.change
  have h:=r.order
  have z:=r.direct (by rw [r.carried,p];omega)
  have k:=r.previous.pair.primitive.2
  exact ⟨l,by omega,by omega,by omega,by omega⟩

theorem high_index (a : b%6=4) (q : b%9=1)
    (e : cost b=price u) (l : cost b=6*b-1) :
    3*u+1=4*b ∧ gate u=b := by
  rcases issued u with g|⟨g,_,h⟩
  · omega
  have p : Primitive (index (price u)) := by unfold Primitive index;omega
  rw [PowerSixOrbit.unchanged p] at h
  unfold index at h
  exact ⟨by omega,by unfold gate;omega⟩

theorem high (r : Reduced ReachesOne H n c s d v t u)
    (f : Row314UnitCore.First ReachesOne (cost b)) (a : b%6=4)
    (e : cost b=price u) (l : cost b=6*b-1) : High b v t u := by
  refine ⟨l,?_⟩
  intro q
  obtain ⟨h,g⟩:=high_index a q e l
  refine ⟨PowerHeadRank.natural f q l,g.symm,h,?_⟩
  have w:=PowerHeadRank.classes f q
  by_cases i : b%72=10
  · have tag:=r.previous.tagged (by omega)
    have k:=r.tight (by omega)
    exact .inl ⟨by have:=tag.2.1;omega,tag.1,k.2.1,k.2.2.1⟩
  have o : b%72=28 ∨ b%72=64 := by rcases w with w|w <;> omega
  have y : u%16=5 := by omega
  have z : route.dest u=u :=
    (PowerSixRedirect.fixed_iff (by omega : u%2=1)).mpr (by
      unfold PowerSixRedirect.Clear;omega)
  exact .inr ⟨o,y,r.index.symm.trans z⟩

theorem all_earlier (r : Reduced ReachesOne H n c s d v t u) (inv : Inv P) :
    PowerSixOrder.Below P v := by
  intro y o l
  have p:=PowerSixTriple.interval invariant one r.previous.pair.ordinary
    (x:=y) (by omega) (by omega)
  have q:=(r.previous.pair.ordinary y o l).mp p
  exact (at_one inv p).trans (at_one inv q).symm

theorem before (f : Row314UnitCore.First ReachesOne (cost b)) (a : b%6=4)
    (q : y%3=1) (s : Split y) (h : y≠b) : cost b < cost y :=
  lt_of_le_of_ne (PowerHeadRank.floor f q s)
    (fun e => h (PowerHeadRank.injective q (by omega) e.symm))

theorem bundle (r : Reduced ReachesOne H n c s d v t u)
    (z : ¬ReachesOne (6*t+1)) :
    ∃ b, Bundle H n c s d b v t u ∧ ¬Q ReachesOne b := by
  have w:=route.same invariant r.previous.pair.primitive.1
  rw [r.index] at w
  have f:=PowerSixExit.least invariant one r.previous.pair.lower (fun a => z (w.mpr a))
  obtain ⟨b,⟨a,e,y⟩,_⟩:=PowerHeadRank.home invariant f
  have g : Row314UnitCore.First ReachesOne (cost b) := e.symm ▸ f
  have l:=r.previous.pair.ordinary
  refine ⟨b,⟨r,PowerHeadRank.due g (by omega),e,?_,PowerHeadRank.original g,
    fun _ q p h => before g a q p h,fun _ i => all_earlier r i,
    fun _ i => PowerHeadRank.global_units g i,fun _ => PowerFirstCover.bounds l f,
    fun _ => PowerFirstCover.balance l f⟩,y⟩
  by_cases o : cost b=2*b-1
  · exact .inl (low r a e o)
  exact .inr (high r g a e (by unfold cost at o ⊢;split_ifs at * <;> omega))

theorem forced (p : 0 < x) (z : ¬ReachesOne x) (H : ℕ → ℕ) :
    ∃ n c s d b v t u, Bundle H n c s d b v t u ∧
      ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*t+1) ∧ ¬Q ReachesOne b := by
  obtain ⟨n,c,s,d,v,t,u,r,l,h⟩:=PowerSixRouted.forced invariant one p z H
  obtain ⟨b,j,g⟩:=bundle r h
  exact ⟨n,c,s,d,b,v,t,u,j,l,h,g⟩

def Solve (H : ℕ → ℕ) := ∀ n c s d b v t u, Bundle H n c s d b v t u →
    Q ReachesOne b ∨ ReachesOne (6*v+1) ∨ ReachesOne (6*t+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve H := by
  refine ⟨fun a _ _ _ _ _ _ _ _ _ => .inr (.inl (collatz_of_open_steps a.1 a.2 _ (by omega))),?_⟩
  intro h
  apply open_steps_of_collatz
  intro x p
  by_contra z
  obtain ⟨n,c,s,d,b,v,t,u,j,l,r,g⟩:=forced p z H
  exact (h n c s d b v t u j).elim g (fun w => w.elim l r)

#print axioms low
#print axioms high_index
#print axioms high
#print axioms all_earlier
#print axioms before
#print axioms bundle
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerHeadJoint
