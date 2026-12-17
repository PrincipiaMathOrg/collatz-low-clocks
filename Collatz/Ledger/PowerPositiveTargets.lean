import Collatz.Ledger.PowerPositivePool
import Collatz.Ledger.PowerNaturalJoint

/-!
# Three prices need at most two fixed targets

Use the least ordinary failure v, the fixed unit target t and the
fixed positive target w. If t differs from v it agrees with w. A
different positive target forces t=v at the full old price. The two
fixed orders then give strict inequalities in opposite directions.
-/
namespace CollatzConjecture.PowerPositiveTargets
open PowerPairTransfer (Inv)
open PowerSixRedirect (route)
open PowerSixPool (fee)
open PowerPositivePool (cost source Earlier High issued bounds respects)
open PowerNaturalRank (price)
open PowerFirstCover (one gap half)
open PowerSixOrbit (head middle)
open PowerHeadJoint (Bundle)
open PowerNaturalJoint (Firsts Order Dual)
open PowerSixCallers (Miss)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 129000
set_option maxHeartbeats 172000000

variable {H : ℕ → ℕ} {n c s d b v t u a i j p q r w y : ℕ}

theorem old (h : Bundle H n c s d b v t u) : route.dest (source b)=t := by
  have a:=h.due.1
  have e:=h.equal
  rcases h.mode with g|g
  · have f:=g.2.2.2.1
    have l:=g.1
    have y : source b=u := by unfold source;unfold PowerHeadRank.cost at l;split_ifs at * <;> omega
    rw [y,h.previous.index]
  have l:=g.1
  rcases PowerSixTariff.issued u with o|⟨_,_,k⟩
  · omega
  have y : source b=PowerSixTariff.index (PowerSixTariff.price u) := by
    have v':=l.symm.trans e
    unfold source PowerSixTariff.index
    unfold PowerHeadRank.cost at l
    split_ifs at * <;> omega
  rw [y,←respects _,k,h.previous.index]

theorem source_bound (e : route.dest (source r)=w) (f : Firsts b r) :
    route.Fixed w ∧ cost route w=price r ∧ ¬ReachesOne (6*w+1) := by
  obtain ⟨o,p⟩:=PowerPositivePool.source_eq f.2.2
  have k:=route.fixed o
  have l:=PowerPositivePool.real invariant f.2.1 f.2.2 route
  rw [e] at k l
  refine ⟨k,l,?_⟩
  intro z
  have h:=(PowerPositivePool.label invariant k).mpr z
  rw [l] at h
  exact f.2.1.missing h

theorem orientation (h : Bundle H n c s d b v t u) (f : Firsts b r)
    (o : y%2=1) (l : y≤u) (z : ¬ReachesOne (6*y+1)) (a : head (middle y)%4=1) :
    y=u ∧ 2*PowerHeadRank.cost b=9*u+1 ∧ u%8=5 := by
  have e:=h.equal
  have i:=PowerSixTariff.floor u
  have k : ¬ReachesOne (PowerSixOrbit.early y) := fun p => z
    ((PowerSixOrbit.right invariant o a).mp ((PowerSixOrbit.earlier invariant o).mpr p))
  have l' : PowerHeadRank.cost b ≤ PowerSixOrbit.early y := by
    by_contra! j
    exact k ((f.1.prior _ (by unfold PowerSixOrbit.early;omega)
      (by unfold PowerSixOrbit.early;omega) j).mpr one)
  unfold PowerSixOrbit.early at l'
  have c:=h.due.1
  have d : y=u := by omega
  have x : 2*PowerHeadRank.cost b=9*u+1 := by omega
  refine ⟨d,x,?_⟩
  rcases PowerSixTariff.issued u with h|⟨h,_,_⟩ <;> omega

theorem positive_high (f : Firsts b r) (e : route.dest (source r)=w)
    (a : head (middle w)%4=1) : source r=w ∧ High w ∧ price r=3*w := by
  obtain ⟨fix,l,z⟩:=source_bound e f
  obtain ⟨o,g⟩:=PowerPositivePool.source_eq f.2.2
  have u:=route.down o
  have d:=(PowerPositivePool.band (source r)).1
  have h : price r ≤ 3*w := by
    by_contra! k
    exact z ((PowerSixOrbit.right invariant fix.1 a).mp
      (f.2.1.earlier _ (by have:=fix.1;omega) k))
  have k : source r=w := by omega
  have c : price r=3*w := by omega
  rw [k] at g
  have s : High w := by unfold PowerPositivePool.raw at g;split_ifs at g <;> omega
  exact ⟨k,s,by omega⟩

theorem earlier_unit (h : Bundle H n c s d b v t u) (f : Firsts b r)
    (a : route.Fixed y) (g : ¬ReachesOne (6*y+1)) : fee route t ≤ fee route y := by
  rw [h.previous.carried,←h.equal]
  obtain ⟨p,m⟩:=PowerSixPool.unit a
  by_contra! s
  exact g ((PowerSixPool.label invariant a).mp ((f.1.prior _ p m s).mpr one))

theorem earlier_positive (f : Firsts b r) (k : cost route w=price r)
    (a : route.Fixed y) (g : ¬ReachesOne (6*y+1)) : cost route w ≤ cost route y := by
  rw [k]
  by_contra! s
  have l:=(bounds a).1
  have o:=a.1
  exact g ((PowerPositivePool.label invariant a).mp (f.2.1.earlier _ (by omega) s))

def Change (b r v t u w : ℕ) :=
  t≠w → v=t ∧ v=u ∧ b≠r ∧ v<w ∧
    fee route t=6*v+1 ∧ fee route t < fee route w ∧ cost route w < cost route t ∧
    PowerNaturalJoint.Switch b r

structure Triple (b r v t u w : ℕ) : Prop where
  dest : route.dest (source r)=w
  fixed : route.Fixed w
  amount : cost route w=price r
  low : ∀ P, PowerPairTransfer.Inv P → Earlier route P (cost route w)
  band : v≤w ∧ w<2*v
  same : v=t ∨ t=w
  change : Change b r v t u w
  front : t≠w → head (middle v)%4=3
  unit : ∀ y, (y=v ∨ y=t) → head (middle y)%4=1 →
    y=u ∧ 2*PowerHeadRank.cost b=9*u+1 ∧ u%8=5
  natural : head (middle w)%4=1 → source r=w ∧ High w ∧ price r=3*w

theorem gather (h : Bundle H n c s d b v t u) (f : Firsts b r) (d' : Dual b r v t u)
    (l : ¬ReachesOne (6*v+1)) (z : ¬ReachesOne (6*t+1)) :
    ∃ w, Triple b r v t u w ∧ ¬ReachesOne (6*w+1) := by
  let w:=route.dest (source r)
  have e : route.dest (source r)=w := rfl
  obtain ⟨a,q,g⟩:=source_bound e f
  have k:=h.previous.order
  have y:=h.previous.previous.pair
  have i:=h.previous.fixed
  have p:=h.previous.ordinary.1
  have c : v≤w := by
    by_contra! j
    exact g (PowerSixFunds.ones invariant one y.ordinary (by omega) (by omega))
  have j : w<2*v := by
    have d:=(bounds a).1
    have m:=(earlier_positive f q p l).trans (bounds p).2
    have:=a.1
    omega
  have changed : Change b r v t u w := by
    intro ne
    have o : b≠r := fun be => ne ((old h).symm.trans ((congrArg
      (fun x => route.dest (source x)) be).trans e))
    obtain ⟨v',t',b',s'⟩:=d'.2.1 o
    have lt:=lt_of_le_of_ne (earlier_unit h f a g)
      (fun k => ne (PowerSixPool.injective i a k))
    have gt:=lt_of_le_of_ne (earlier_positive f q i z)
      (fun k => ne (PowerPositivePool.injective a i k).symm)
    have old_price : fee route t=6*v+1 := by
      rw [h.previous.carried,←h.equal]
      have pos:=h.due.1
      rcases h.mode with mode|mode
      · have:=mode.1;omega
      exact (o (d'.1 mode.1).1.symm).elim
    exact ⟨by omega,v',o,by omega,old_price,lt,gt,s'⟩
  have uni : ∀ y, (y=v ∨ y=t) → head (middle y)%4=1 →
      y=u ∧ 2*PowerHeadRank.cost b=9*u+1 ∧ u%8=5 := by
    intro m o r
    rcases o with rfl|rfl
    · exact orientation h f p.1 y.order l r
    exact orientation h f i.1 k.2.1 z r
  refine ⟨w,⟨e,a,q,?_,⟨c,j⟩,?_,changed,?_,uni,positive_high f e⟩,g⟩
  · intro P inv
    rw [q]
    exact (PowerPositivePool.earlier_iff inv route _).mpr
      (PowerNaturalRank.globally f.2.1 inv)
  · by_cases d : t=w
    · exact .inr d
    exact .inl (changed d).1
  intro ne
  have d:=(changed ne).2.2.2.2.1
  rw [h.previous.carried,←h.equal] at d
  have z' : head (middle v)%4≠1 := by
    intro gg
    have s':=uni v (.inl rfl) gg
    omega
  have h':=PowerSixOrbit.odd (a:=middle v) (by have:=p.1;unfold middle;omega)
  omega

structure Required (H : ℕ → ℕ) (n c s d b v t u a i j p q r w : ℕ) : Prop where
  previous : PowerNaturalJoint.Required H n c s d b v t u a i j p q r
  targets : Triple b r v t u w
  outer : ¬Q ReachesOne r ∧ ¬Q ReachesOne (gap q) ∧ ¬Q ReachesOne (half j) ∧
    Miss ReachesOne n c s d ∧ ¬Q ReachesOne b

theorem forced (x : ℕ) (pos : 0<x) (no : ¬ReachesOne x) (H : ℕ → ℕ) :
    ∃ n c s d b v t u a i j p q r w, Required H n c s d b v t u a i j p q r w ∧
      ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*w+1) := by
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,k,m,g,e,y,f,l,z⟩:=PowerNaturalJoint.forced pos no H
  obtain ⟨w,h,i'⟩:=gather k.previous.previous.previous k.firsts k.joint l z
  exact ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,⟨k,h,m,g,e,y,f⟩,l,i'⟩

def Solve (H : ℕ → ℕ) := ∀ n c s d b v t u a i j p q r w,
    Required H n c s d b v t u a i j p q r w →
    ReachesOne (6*v+1) ∨ ReachesOne (6*w+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve H := by
  constructor
  · intro h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact .inl (collatz_of_open_steps h.1 h.2 _ (by omega))
  intro h
  apply open_steps_of_collatz
  intro x pos
  by_contra no
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,w,k,l,z⟩:=forced x pos no H
  exact (h n c s d b v t u a i j p q r w k).elim l z

#print axioms old
#print axioms source_bound
#print axioms orientation
#print axioms positive_high
#print axioms earlier_unit
#print axioms earlier_positive
#print axioms gather
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerPositiveTargets
