import Collatz.Ledger.PowerNaturalRank
import Collatz.Ledger.PowerOneTwentyEighthFirst

/-!
# Intersect the positive and unit minima at their physical comparisons

A high unit price fixes the same address in both orders. A change
can start only at a full sixfold price and has two explicit ranges.
The exceptional low price also gives a smaller odd address, which
may be valid even when its even home is not.
-/
namespace CollatzConjecture.PowerNaturalJoint
open PowerFirstRay (Split)
open PowerFirstCover (one gap half)
open PowerHeadRank (cost)
open PowerNaturalRank (price Interval)
open PowerHeadJoint (Bundle)
open PowerSixCallers (Miss Bar barred)
open PowerHeightSlice (buyer)
open PowerGapPrice (Late)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 130000
set_option maxHeartbeats 162000000

variable {H : ℕ → ℕ} {a b r i j p q n c s d v t u x : ℕ}

def Switch (b r : ℕ) :=
  (cost r=6*r-1 ∧ price r=4*r-1 ∧ 2*r<b ∧ b<3*r ∧
    (b%54=16 → 9*r+1<4*b)) ∨
  (cost r=2*r-1 ∧ r%54=16 ∧ price r=(16*r-13)/9 ∧ b%54≠16 ∧ b<r ∧ 8*r<9*b+2)

def Order (b r : ℕ) :=
  b=r ∨ (cost b < cost r ∧ price r < price b ∧ cost b=2*b-1 ∧ Switch b r)

theorem compare (h : b%6=4) (k : r%6=4) (l : cost b≤cost r) (g : price r≤price b) :
    Order b r := by
  by_cases eq : b=r
  · exact .inl eq
  have lt:=lt_of_le_of_ne l (fun e => eq
    (PowerHeadRank.injective (by omega) (by omega) e))
  have gt:=lt_of_le_of_ne g (fun e => eq (PowerNaturalRank.injective h k e.symm))
  have s:=(PowerNaturalRank.sizes (b:=r) (by omega)).2.2.1
  have p:=(PowerNaturalRank.sizes (b:=b) (by omega)).2.1
  have z : PowerSixOrbit.head b%4=1 := by
    by_contra e
    rw [cost,ite_eq_right e] at lt
    conv_rhs at gt => rw [price,ite_eq_right e]
    omega
  refine .inr ⟨lt,gt,by rw [cost,ite_eq_left z],?_⟩
  rw [cost,ite_eq_left z] at lt p
  conv_rhs at gt => rw [price,ite_eq_left z]
  by_cases y : PowerSixOrbit.head r%4=1
  · right
    rw [cost,ite_eq_left y] at lt
    rw [price,ite_eq_left y] at gt
    refine ⟨by rw [cost,ite_eq_left y],?_⟩
    have r16 : r%54=16 := by split_ifs at gt <;> omega
    rw [ite_eq_left r16] at gt
    exact ⟨r16,by rw [price,ite_eq_left y,ite_eq_left r16],by split_ifs at gt <;> omega,
      by omega,by split_ifs at gt <;> omega⟩
  left
  rw [cost,ite_eq_right y] at lt
  rw [price,ite_eq_right y] at gt
  exact ⟨by rw [cost,ite_eq_right y],by rw [price,ite_eq_right y],
    by split_ifs at gt <;> omega,by omega,fun e => by rw [ite_eq_left e] at gt;omega⟩

theorem aligned (h : b%6=4) (w : Order b r) (e : cost b=6*b-1) :
    r=b ∧ price r=4*b-1 ∧ shortcutStep (price r)=cost b := by
  have y : r=b := by rcases w with w|w <;> omega
  subst r
  have g : price b=4*b-1 := by unfold cost at e;unfold price;split_ifs at * <;> omega
  refine ⟨rfl,g,?_⟩
  rw [g,e,shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
  omega

def Odd (r : ℕ) :=
  r%54=16 → cost r=2*r-1 →
    ∃ y, y%24=7 ∧ 9*y=4*r-1 ∧ y<r ∧ price y=price r ∧
      (y%9=1 ↔ r%162=124) ∧ ¬Q ReachesOne y ∧
      (y%9=1 → PowerFirstRay.First id y ∧ PowerFirstRay.First price y)

theorem odd (f : PowerSixBand.First ReachesOne (price r)) : Odd r := by
  intro s h
  have q : PowerSixOrbit.head r%4=1 := by unfold cost at h;split at h <;> omega
  have t : price r=(16*r-13)/9 := by rw [price,ite_eq_left q,ite_eq_left s]
  let y:=(4*r-1)/9
  have z : y%24=7 ∧ 9*y=4*r-1 := by unfold y;omega
  have g : price y=4*y-1 := by
    have e : PowerSixOrbit.head y%4=3 := by
      rw [PowerSixOrbit.head,dite_eq_right (by omega)];omega
    rw [price,ite_eq_right (by omega)]
  have a : price y=price r := by omega
  have u : ¬Q ReachesOne y := fun i => f.missing (a ▸
    ((PowerNaturalRank.call invariant (by omega)).mp i).mp (f.earlier _ (by omega) (by omega)))
  refine ⟨y,z.1,z.2,by omega,a,by omega,u,?_⟩
  intro k
  have d : PowerFirstRay.Split y := ⟨_,invariant,u⟩
  constructor
  · refine ⟨⟨by omega,k⟩,d,?_⟩
    intro P inv x pos _ lt
    have p:=(PowerNaturalRank.sizes pos).2.2.2
    change x<y at lt
    exact PowerNaturalRank.paid inv (PowerNaturalRank.globally f inv) pos (by omega)
  refine ⟨⟨by omega,k⟩,d,?_⟩
  intro P inv x pos _ lt
  exact PowerNaturalRank.paid inv (PowerNaturalRank.globally f inv) pos (lt.trans_eq a)

def Firsts (b r : ℕ) :=
  Row314UnitCore.First ReachesOne (cost b) ∧
    PowerSixBand.First ReachesOne (price r) ∧ r%6=4

theorem choose (h : Bundle H n c s d b v t u) (z : ¬Q ReachesOne b) :
    ∃ r, Firsts b r ∧ ¬Q ReachesOne r := by
  have a:=h.due.1
  have f:=(PowerHeadRank.exact_failure invariant (b:=b) (by omega)).mp
    ⟨h.due.2 _ invariant,z⟩
  have miss : ¬ReachesOne (cost b) := fun t => f.differs (iff_of_true t one)
  obtain ⟨m,_,g⟩:=PowerSixBand.first one (by have:=f.large;omega) miss
  obtain ⟨r,⟨s,e,w⟩,_⟩:=PowerNaturalRank.home invariant g
  subst m
  exact ⟨r,⟨f,g,s⟩,w⟩

theorem orders (h : b%6=4) (d : Firsts b r) (z : ¬Q ReachesOne b)
    (k : ¬Q ReachesOne r) : Order b r := by
  have a:=d.2.2
  exact compare h a (PowerHeadRank.floor d.1 (by omega) ⟨_,invariant,k⟩)
    (PowerNaturalRank.floor d.2.1 (by omega) ⟨_,invariant,z⟩)

def Both (b r x : ℕ) :=
  (cost b≤cost x ∧ price r≤price x) ∧
    ((x≠b ∧ x≠r) → cost b<cost x ∧ price r<price x)

theorem both (h : b%6=4) (d : Firsts b r) (q : x%6=4) (z : Split x) :
    Both b r x := by
  have l:=PowerHeadRank.floor d.1 (by omega) z
  have g:=PowerNaturalRank.floor d.2.1 (by omega) z
  exact ⟨⟨l,g⟩,fun k => ⟨lt_of_le_of_ne l (fun t => k.1
    (PowerHeadRank.injective (by omega) (by omega) t.symm)),
    lt_of_le_of_ne g (fun t => k.2 (PowerNaturalRank.injective q d.2.2 t.symm))⟩⟩

def Dual (b r v t u : ℕ) :=
  (cost b=6*b-1 → r=b ∧ price r=4*b-1 ∧ shortcutStep (price r)=cost b) ∧
    (b≠r → v=u ∧ t=u ∧ b=3*u+1 ∧ Switch b r) ∧
    3*v ≤ price r ∧ price r ≤ cost b ∧ 2*cost b ≤ 3*price r+1

theorem dual (h : Bundle H n c s d b v t u) (d' : Firsts b r) (w : Order b r) :
    Dual b r v t u := by
  have high:=aligned h.due.1 w
  have l : 3*v ≤ price r := by
    by_contra! bad
    have f:=d'.2.1
    exact f.missing (PowerSixTriple.interval invariant one h.previous.previous.pair.ordinary
      (by have:=f.high;omega) bad)
  have a:=h.due.1
  have y:=d'.2.2
  have wa:=PowerNaturalRank.sizes (b:=b) (by omega)
  have wb:=PowerNaturalRank.sizes (b:=r) (by omega)
  refine ⟨high,?_,l,?_,?_⟩
  · intro ne
    have u':=(Or.resolve_left w ne)
    rcases h.mode with q|q
    · exact ⟨q.2.1,q.2.2.1,q.2.2.2.1,u'.2.2.2⟩
    exact (ne (high q.1).1.symm).elim
  · rcases w with eq|w
    · subst r;exact wa.2.1
    exact w.2.1.le.trans wa.2.1
  rcases w with eq|w
  · subst r;exact wa.2.2.1
  exact (Nat.mul_le_mul_left _ w.1.le).trans wb.2.2.1

structure Aligned (b r q : ℕ) : Prop where
  same : r=b
  value : price r=4*b-1
  lifts : shortcutStep (price r)=cost b
  cap : price r≤54*(25+243*q)-3
  same_on_valid : b%9=1 → PowerFirstRay.First id b ∧ PowerFirstRay.First price b ∧
    PowerFirstRay.First cost b

theorem late (h : PowerOneTwentyEighthFirst.Required H n c s d b v t u a i j p q)
    (d' : Firsts b r) (w : Order b r) (g : Late v (25+243*q)) : Aligned b r q := by
  have e:=(h.late g).2.2.2.2.1
  have z:=h.previous.previous
  have k:=z.due.1
  obtain ⟨eq,x,y⟩:=aligned k w e
  have cap:=h.bound.2.1.2.1
  have price_eq:=z.equal
  refine ⟨eq,x,y,by omega,?_⟩
  intro ok
  subst r
  exact ⟨PowerNaturalRank.natural d'.2.1 k ok x,
    PowerNaturalRank.original d'.2.1 k ok,z.at_nine ok⟩

structure Required (H : ℕ → ℕ) (n c s d b v t u a i j p q r : ℕ) : Prop where
  previous : PowerOneTwentyEighthFirst.Required H n c s d b v t u a i j p q
  firsts : Firsts b r
  due : PowerNaturalRank.Due r
  order : Order b r
  joint : Dual b r v t u
  alternate : Odd r
  prices : ∀ x, x%6=4 → Split x → Both b r x
  paid : ∀ P, PowerPairTransfer.Inv P → Interval P (price r)
  same : Late v (25+243*q) → Aligned b r q
  valid : r%9=1 → Bar n c s d r ∧ PowerFirstRay.First price r ∧
    PowerSixtyFourthRank.rank (half j) ≤ PowerSixtyFourthRank.rank r ∧
    PowerOneTwentyEighthRank.rank (gap q) ≤ PowerOneTwentyEighthRank.rank r

theorem gather (h : PowerOneTwentyEighthFirst.Required H n c s d b v t u a i j p q)
    (z : ¬Q ReachesOne b) :
    ∃ r, Required H n c s d b v t u a i j p q r ∧ ¬Q ReachesOne r := by
  have e:=h.previous.previous
  obtain ⟨r,g,k⟩:=choose e z
  have f:=g.2.1
  have w:=orders e.due.1 g z k
  refine ⟨r,⟨h,g,PowerNaturalRank.due f g.2.2,w,dual e g w,odd f,
    fun _ a z => both e.due.1 g a z,fun _ i => PowerNaturalRank.globally f i,
    late h g w,?_⟩,k⟩
  intro a
  have u : Row314CriticalTransfer.Valid r := ⟨by omega,a⟩
  exact ⟨barred e.previous.previous.context u k,PowerNaturalRank.original f g.2.2 a,
    PowerSixCallers.stop h.previous.window.current.low u k,
    PowerSixCallers.stop h.current.low u k⟩

theorem forced (pos : 0<x) (no : ¬ReachesOne x) (H : ℕ → ℕ) :
    ∃ n c s d b v t u a i j p q r, Required H n c s d b v t u a i j p q r ∧
      ¬Q ReachesOne r ∧ ¬Q ReachesOne (gap q) ∧ ¬Q ReachesOne (half j) ∧
      Miss ReachesOne n c s d ∧ ¬Q ReachesOne b ∧
      ¬ReachesOne (6*v+1) ∧ ¬ReachesOne (6*t+1) := by
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,h,z,k,y,m,l,e⟩:=
    PowerOneTwentyEighthFirst.forced pos no H
  obtain ⟨r,g,f⟩:=gather h m
  exact ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,g,f,z,k,y,m,l,e⟩

def Solve (H : ℕ → ℕ) := ∀ n c s d b v t u a i j p q r,
    Required H n c s d b v t u a i j p q r →
    Q ReachesOne r ∨ Q ReachesOne (gap q) ∨ Q ReachesOne (half j) ∨
      ¬Miss ReachesOne n c s d ∨ Q ReachesOne b ∨
      ReachesOne (6*v+1) ∨ ReachesOne (6*t+1)

theorem open_steps_iff (H : ℕ → ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Solve H := by
  constructor
  · intro h _ _ _ _ _ _ _ _ _ _ _ _ _ _ w
    have k:=w.due.1
    have f:=collatz_of_open_steps h.1 h.2
    exact .inl (iff_of_true (f _ (by omega)) (f _ (by omega)))
  intro h
  apply open_steps_of_collatz
  intro x pos
  by_contra no
  obtain ⟨n,c,s,d,b,v,t,u,a,i,j,p,q,r,f,g,z,k,y,m,l,e⟩:=forced pos no H
  rcases h n c s d b v t u a i j p q r f with w|w|w|w|w|w|w
  · exact g w
  · exact z w
  · exact k w
  · exact w y
  · exact m w
  · exact l w
  exact e w

#print axioms compare
#print axioms aligned
#print axioms odd
#print axioms choose
#print axioms orders
#print axioms both
#print axioms dual
#print axioms late
#print axioms gather
#print axioms forced
#print axioms open_steps_iff
end CollatzConjecture.PowerNaturalJoint
