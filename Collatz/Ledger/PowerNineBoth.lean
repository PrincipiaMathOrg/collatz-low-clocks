import Collatz.Ledger.PowerNineOpposite

/-!
# Four possible joins and the smaller of two opposite failures

The lower-rank comparisons retain their original prices. An earlier
implication can be followed forward below the first forward failure,
and backward below the first reverse failure. A join between any
of the two true and two false endpoints is sufficient.
-/
namespace CollatzConjecture.PowerNineBoth
open PowerHeightNineReverse (unit Up Down second normalize)
open PowerNineOpposite (First forward_bad reverse_bad)
open PowerNinePrimitive (Ready Residual shift Low)
open PowerPairTransfer (Inv Call Test success price sub_value)
open PowerHeightBand (Hit)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (Demand rank)
open Row314CommonRank (Below)
open PowerBoundaryBasin (top)
open ThreeHeightSixGateCertificates (Form value)
open Row314PositiveFloor (line)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 120000000
set_option maxRecDepth 130000
set_option exponentiation.threshold 12000

variable {n t s i u v : ℕ} {P R : ℕ → Prop}

def Cross (R : ℕ → Prop) (i : ℕ) :=
  ∃ (f : Form) (k j : ℕ) (cs : List Call), 0<f.slope ∧ i=value f j ∧
    success shift f k cs=true ∧ ∀ c∈cs, 0<c.index.slope ∧ R (value c.index j)

def Same (P : ℕ → Prop) (i : ℕ) := P (unit i) ↔ P (9*unit i)

theorem reduce (inv : Inv P) (h : Cross R t) (bad : ¬Same P t) :
    ∃ i, 0 < i ∧ i<t ∧ R i ∧ ¬Same P i := by
  obtain ⟨f,k,j,cs,fp,rfl,ok,keep⟩:=h
  have eq (i : ℕ) : Same P i ↔ Test second P i :=
    iff_congr (normalize inv i).1 (normalize inv i).2
  obtain ⟨i,l,x,b,z⟩:=PowerPairTrace.leaf_failure inv ok j
    (fun p => bad ((eq _).mpr p))
  obtain ⟨m,g,c,h,rfl⟩:=l
  have e : m=j := PowerHarmonic.coeff fp g.symm
  subst m
  have u:=keep c h
  change value c.index j<0+1*value f j at b
  rw [Nat.one_mul,Nat.zero_add] at b
  exact ⟨_,x,b,u.2,fun yes => z ((eq _).mp yes)⟩

theorem least (a : First ReachesOne n t) (b : First (top ReachesOne) n s) :
    ¬Cross (Ready n) (min t s) := by
  have bad : ¬Same ReachesOne (min t s) := by
    rcases le_total t s with h|h
    · rw [min_eq_left h]
      exact fun p => a.failure p.mp
    rw [min_eq_right h]
    exact fun p => b.failure ((PowerNineOpposite.flip _).mpr p.mpr)
  intro g
  obtain ⟨j,_,h,r,q⟩:=reduce invariant g bad
  exact q ⟨a.earlier j (lt_min_iff.mp h).1 r,
    (PowerNineOpposite.flip _).mp (b.earlier j (lt_min_iff.mp h).2 r)⟩

inductive Join (n t s : ℕ) : ℕ → ℕ → Prop
  | meet {x y i j} (e : shortcutStep^[i] x=shortcutStep^[j] y) : Join n t s x y
  | paid {x y} (h : Hit (buyer n) y) : Join n t s x y
  | low {c} (p : 0<c) (q : c%9=1) (w : rank c<rank (buyer n)) :
      Join n t s c (9*c-1)
  | lowBack {c} (p : 0<c) (q : c%9=1) (w : rank c<rank (buyer n)) :
      Join n t s (9*c-1) c
  | up {j} (r : Ready n j) (w : j<t) : Join n t s (unit j) (9*unit j)
  | down {j} (r : Ready n j) (w : j < s) : Join n t s (9*unit j) (unit j)
  | link {x y z} (l : Join n t s x y) (r : Join n t s y z) : Join n t s x z

theorem sound (d : Demand (buyer n)) (h : Below rank ReachesOne (buyer n))
    (a : First ReachesOne n t) (b : First (top ReachesOne) n s)
    (j : Join n t s u v) : ReachesOne u → ReachesOne v := by
  induction j with
  | @meet x y i j e =>
    have p:=line invariant i x
    rw [e] at p
    exact fun g => (line invariant j y).mpr (p.mp g)
  | paid w => exact fun _ => PowerNineOpposite.one d h w
  | low p q w => exact (h _ p q w).mp
  | lowBack p q w => exact (h _ p q w).mpr
  | up r w => exact a.earlier _ w r
  | down r w => exact (PowerNineOpposite.flip _).mp (b.earlier _ w r)
  | link _ _ i j => exact fun x => j (i x)

def Apart (n t s : ℕ) :=
  ∀ x y, (x=unit t ∨ x=9*unit s) → (y=9*unit t ∨ y=unit s) → ¬Join n t s x y

structure Pair (n t s : ℕ) : Prop where
  left : Residual n t
  right : Residual n s
  distinct : t≠s
  target : ¬Hit (buyer n) (9*unit t)
  other : ¬Hit (buyer n) (unit s)
  smaller : ¬Cross (Ready n) (min t s)
  apart : Apart n t s

theorem forced (z : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ n t s, Demand (buyer n) ∧ Below rank ReachesOne (buyer n) ∧
      Pair n t s ∧ ¬Up ReachesOne t ∧ ¬Down ReachesOne s := by
  obtain ⟨n,t,s,d,h,a,b,u,x,y⟩:=PowerNineOpposite.both z
  refine ⟨n,t,s,d,h,⟨a.residue,b.residue,u,x,y,least a b,?_⟩,a.failure,
    fun f => b.failure ((PowerNineOpposite.flip _).mpr f)⟩
  intro i j p q e
  have g : ReachesOne i := by
    rcases p with rfl|rfl
    · exact (forward_bad a).1
    exact (reverse_bad b).1
  have k:=sound d h a b e g
  rcases q with rfl|rfl
  · exact (forward_bad a).2 k
  exact (reverse_bad b).2 k

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Demand (buyer n) → Below rank ReachesOne (buyer n) →
      ∀ t s, Pair n t s → Up ReachesOne t ∨ Down ReachesOne s := by
  constructor
  · intro ok _ _ _ i _ _
    exact .inl (PowerHeightNine.all_of_open ok i).mp
  intro h
  by_contra bad
  obtain ⟨i,j,k,d,l,p,a,b⟩:=forced bad
  exact (h i d l j k p).elim a b

theorem solve (inv : Inv P) (h : ∀ i, Low i → ¬Cross Low i → Same P i) :
    ∀ i, Low i → Same P i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ t ih =>
    intro v
    by_cases a : Cross Low t
    · by_contra z
      obtain ⟨i,_,s,g,b⟩:=reduce inv a z
      exact b (ih i s g)
    exact h _ v a

theorem uniform_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, Low t → ¬Cross Low t → Same ReachesOne t := by
  constructor
  · intro ok i _ _
    exact PowerHeightNine.all_of_open ok i
  intro h
  apply PowerNineTwo.forward_iff.mpr
  intro i p l r
  exact (solve invariant h i ⟨p,l,r⟩).mp

#print axioms reduce
#print axioms least
#print axioms sound
#print axioms forced
#print axioms open_steps_iff
#print axioms solve
#print axioms uniform_iff
end CollatzConjecture.PowerNineBoth
