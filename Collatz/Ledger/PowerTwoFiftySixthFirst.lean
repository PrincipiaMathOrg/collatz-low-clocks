import Collatz.Ledger.PowerTwoFiftySixthRank
import Collatz.Ledger.PowerOddStable

/-!
# The two minima at 26 mod 512 with the actual earlier buyers

The new line is the even half of the equal-slope gap of three.
The global minimum only moves along the old minimum's own calls.
When the actual minimum is late its index is 3 modulo 4.
Both exact prices are now at their least equivalent odd indices.
-/
namespace CollatzConjecture.PowerTwoFiftySixthFirst
open PowerFirstTrack (Site Step)
open PowerFirstRay (First Split Moved)
open PowerFirstCover (Gap gap one)
open PowerSixCallers (Bar barred)
open PowerGapPrice (Late Pinned)
open PowerOneTwentyEighthFirst (Early funds)
open PowerTwoFiftySixthRank (rank push Demand)
open Row314CriticalTransfer (Active)
open PowerSixGraph (Funds)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 136000
set_option maxHeartbeats 192000000
set_option exponentiation.threshold 10000

variable {H : ℕ → ℕ} {n c s d b v t u a i j p q r w e f l m x : ℕ}

def line (k : ℕ) := gap (2*k)

theorem address (k : ℕ) : line k=7570+147456*k := by unfold line gap;omega

theorem move (o : First PowerOneTwentyEighthRank.rank (gap p)) (g : First rank (line l)) :
    (p=2*l ∨ (p%2=1 ∧ Moved push.plan (gap p) (line l))) ∧
    line l < 2^84*gap p := by
  rcases PowerFirstRay.successor (R:=push.plan) o g with eq|z
  · exact ⟨.inl (by unfold line gap at eq;omega),by unfold line gap at eq ⊢;omega⟩
  have h : gap p%147456=81298 := z.call.1
  exact ⟨.inr ⟨by unfold gap at h;omega,z⟩,z.check.2.1⟩

theorem top : PowerHeightFloor.Back rank PowerOwnerRelease.price 641 := by
  have a : PowerHeightFloor.Back rank PowerOneTwentyEighthRank.rank 84 :=
    PowerActualFloor.ray push.plan _ rfl
  exact PowerHeightFloor.join a PowerOneTwentyEighthFirst.top

theorem small {U : ℕ → ℕ} (h : Site U (gap p) (gap q)) (g : Gap p v u) (d : p≠q) :
    Early v u p := by
  have ne : gap p≠gap q := by unfold gap;omega
  have low:=h.low _ h.first.valid.1 h.first.valid.2 (h.order.resolve_left ne).1
  let z:=25+243*p
  have y : PowerGapThree.Test ReachesOne z := (PowerGapThree.buyer invariant p).mp low
  have a:=PowerFirstCover.failure h.first.split
    (x:=81*z-1) (y:=81*z-4) (fun _ k => PowerGapThree.buyer k p)
  have b : ¬ReachesOne (81*z-1) := fun v => a ⟨v,y.mp v⟩
  have c : ¬ReachesOne (81*z-4) := fun v => b (y.mpr v)
  have d : ¬ReachesOne (16*z-1) :=
    fun v => b ((PowerGapThree.source invariant (by unfold z;omega)).mp v)
  have w:=g.1.2.2.1 d
  have f:=PowerSixTariff.floor u
  rw [show 81*z-1=2024+19683*p by unfold z;omega] at b
  rw [show 81*z-4=2021+19683*p by unfold z;omega] at c
  exact ⟨by omega,by omega,by unfold gap;omega,b,c⟩

def Distinct (v p q l m : ℕ) :=
  l=m ∨ (p≠q ∧ 3*v≤399+3888*p ∧ 3*v≤399+7776*l ∧ 2*m<l)

theorem coupled (t : p=q → Step push.plan (gap p) (line l) (line m))
    (e : l≠m → Early v u (2*l)) (g : p≠q → Early v u p)
    (r : Late v (25+486*m)) : Distinct v p q l m := by
  by_cases z : l=m
  · exact .inl z
  have f:=(e z).1
  unfold Late at r
  have a : p≠q := by
    intro h
    have c : line l ≤ line m := by
      rcases t h with c|c
      · exact (c.1.trans c.2.symm).le
      exact c.2.2.2.1
    rw [address,address] at c
    omega
  exact .inr ⟨a,(g a).1,by omega,by omega⟩

structure Required (H : ℕ → ℕ) (n c s d b v t u a i j p q r w e f l m : ℕ) : Prop where
  previous : PowerOddStable.Required H n c s d b v t u a i j p q r w e f
  current : Site rank (line l) (line m)
  need : Demand (line l) ∧ Demand (line m)
  move : p=2*l ∨ (p%2=1 ∧ Moved push.plan (gap p) (line l))
  size : line l < 2^84*gap p
  together : p=q → Step push.plan (gap p) (line l) (line m)
  bound : Gap (2*l) v u ∧ Gap (2*m) v u
  small : l≠m → Early v u (2*l)
  same : Late v (25+486*l) → l=m
  distinct : Late v (25+486*m) → Distinct v p q l m
  late : Late v (25+486*m) → m%4=3 ∧ Pinned b v t u (2*m) ∧ PowerNaturalJoint.Aligned b r (2*m)
  caps : Funds ReachesOne (line l) (2^2772) ∧ Funds ReachesOne (line m) (2^2772)
  blocked : Bar n c s d (line m)
  apart : s≠line m ∧ d≠line m

theorem align (g : PowerNaturalJoint.Required H n c s d b v t u a i j p q r)
    (w : Gap l v u) (pin : Pinned b v t u l) : PowerNaturalJoint.Aligned b r l := by
  have e:=pin.2.2.2.2.1
  have z:=g.previous.previous.previous
  have k:=z.due.1
  obtain ⟨eq,x,y⟩:=PowerNaturalJoint.aligned k g.order e
  have cap:=w.1.2.1
  have price_eq:=z.equal
  refine ⟨eq,x,y,by omega,?_⟩
  intro ok
  subst r
  exact ⟨PowerNaturalRank.natural g.firsts.2.1 k ok x,
    PowerNaturalRank.original g.firsts.2.1 k ok,z.at_nine ok⟩

theorem unit_missing (g : PowerNaturalJoint.Required H n c s d b v t u a i j p q r) :
    ¬ReachesOne (6*t+1) := by
  have z:=g.previous.previous.previous
  intro h
  have p:=(PowerSixPool.label invariant z.previous.fixed).mpr h
  rw [z.previous.carried,←z.equal] at p
  exact g.firsts.1.differs (iff_of_true p one)

theorem gather (h : PowerOddStable.Required H n c s d b v t u a i j p q r w e f) :
    ∃ l m, Required H n c s d b v t u a i j p q r w e f l m ∧ ¬Q ReachesOne (line m) := by
  have z:=h.previous.outer.2.1
  have a':=h.previous.previous
  have w':=a'.previous
  have old:=w'.current
  have home:=w'.previous.previous
  obtain ⟨x',y',o,k⟩:=PowerFirstTrack.next_site push.plan old.valid z
  have g : Active rank y' := ⟨o.valid,ReachesOne,invariant,o.low,k⟩
  have xx:=PowerTwoFiftySixthRank.residue o.first.active
  have yy:=PowerTwoFiftySixthRank.residue g
  obtain ⟨l,rfl⟩ : ∃ l, x'=line l := ⟨x'/147456,by rw [address];omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, y'=line m := ⟨y'/147456,by rw [address];omega⟩
  have path:=move old.first o.first
  have aa:=home.gaps (2*l) o.first.split
  have bb:=home.gaps (2*m) o.split
  have sm : l≠m → Early v u (2*l) := fun j => small o aa (by omega)
  have step : p=q → Step push.plan (gap p) (line l) (line m) := by
    intro eq
    subst p
    exact PowerFirstTrack.advance (R:=push.plan) old.first o z k
  have ctx:=home.previous.previous.context
  refine ⟨l,m,⟨h,o,⟨PowerTwoFiftySixthRank.exact_demand.mp o.first.active,
    PowerTwoFiftySixthRank.exact_demand.mp g⟩,path.1,path.2,step,⟨aa,bb⟩,sm,?_,
    coupled step sm w'.small,?_,funds top o k,barred ctx o.valid k,?_⟩,k⟩
  · intro late
    by_contra ne
    have y:=(sm ne).1
    unfold Late at late
    omega
  · intro late
    have pin:=PowerGapPrice.pin (j:=2*m) home (unit_missing a') o.split
      (by unfold Late at late ⊢;omega)
    exact ⟨by have:=pin.1;omega,pin,align a' bb pin⟩
  have ps:=PowerSixCallers.paper_profile ctx.paper
  have pd:=Row314MixedRank.profile ctx.mixed
  rw [address]
  omega

theorem forced (x : ℕ) (pos : 0<x) (no : ¬ReachesOne x) (H : ℕ → ℕ) :
    ∃ n c s d b v t u a i j p q r w e f l m, Required H n c s d b v t u a i j p q r w e f l m ∧
      ¬Q ReachesOne (line m) ∧ ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*f+1) := by
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,e,f,h,y,z⟩:=PowerOddStable.forced x pos no H
  obtain ⟨l,m,k,o⟩:=gather h
  exact ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,e,f,l,m,k,o,y,z⟩

def Solve (H : ℕ → ℕ) := ∀ n c s d b v t u a i j p q r w e f l m,
    Required H n c s d b v t u a i j p q r w e f l m →
    Q ReachesOne (line m) ∨ ReachesOne (6*v+1) ∨ ReachesOne (6*f+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve H := by
  constructor
  · intro h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact .inr (.inl (collatz_of_open_steps h.1 h.2 _ (by omega)))
  intro h
  apply open_steps_of_collatz
  intro x pos
  by_contra no
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,e,f,l,m,k,y,z,g⟩:=forced x pos no H
  rcases h n c s d b v t u a i j p q r w e f l m k with d|d|d
  · exact y d
  · exact z d
  exact g d

#print axioms address
#print axioms move
#print axioms top
#print axioms small
#print axioms coupled
#print axioms align
#print axioms unit_missing
#print axioms gather
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerTwoFiftySixthFirst
