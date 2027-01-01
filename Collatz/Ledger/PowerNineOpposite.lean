import Collatz.Ledger.PowerHitBuyer

/-!
# Both orientations of the least failures at a single actual buyer

A buyer demanding a false comparison has two different residual
indices, with a failed implication in each direction. Each is least
among received failures of its own direction. The choice of direction
in the resulting criterion may depend on the buyer.
-/
namespace CollatzConjecture.PowerNineOpposite
open PowerHeightNineReverse (unit Up Down)
open PowerHeightNine (Close Call)
open PowerHeightNineDirected (Reach)
open PowerHeightNineTable (Nine)
open PowerHeightBand (Hit)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (Demand rank)
open PowerNineLevel (depth)
open PowerNineGuard (Low)
open PowerPairTransfer (Inv)
open PowerNinePrimitive (Ready Residual Covered)
open PowerNineTwo (Received)
open PowerBoundaryBasin (top invert)
open Row314CommonRank (Below)
open Row314PositiveFloor (line)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 133000000
set_option maxRecDepth 135000
set_option exponentiation.threshold 12000

variable {n t s x : ℕ} {P : ℕ → Prop}

def Pays (P : ℕ → Prop) (n : ℕ) :=
  ∀ j, Close (buyer n) j → Nine P j

structure First (P : ℕ → Prop) (n t : ℕ) : Prop where
  residue : Residual n t
  failure : ¬Up P t
  earlier : ∀ i, i<t → Ready n i → Up P i

def Live (P : ℕ → Prop) (n t : ℕ) := Received n t ∧ ¬Up P t

theorem one (a : Demand (buyer n)) (low : Below rank ReachesOne (buyer n))
    (h : Hit (buyer n) x) : ReachesOne x := by
  obtain ⟨k,y,e,p,r⟩:=h
  have l:=line invariant k x
  rw [e] at l
  have g:=PowerHeightFloor.compare invariant a low r p (le_refl _)
    (show 0 < (1:ℕ) by decide) p
  exact l.mpr (g.mpr ⟨0,rfl⟩)

theorem reach (inv : Inv P) (h : Call n t) (u : ¬Close (buyer n) t)
    (bad : ¬Nine P t) : ∃ j, Reach n j ∧ ¬Up P j := by
  by_cases ok : Up P t
  · cases t with
    | zero => exact (Nat.lt_irrefl _ (PowerHeightNine.bounds h).1).elim
    | succ k =>
      have v : ¬Down P (k+1) := fun g => bad ⟨ok,g⟩
      obtain ⟨j,r,m⟩:=PowerHeightNineReverse.failure inv v
      exact ⟨j,.inr ⟨k,h,u,r⟩,m⟩
  exact ⟨t,.inl h,ok⟩

theorem live (inv : Inv P) (pay : Pays P n) (h : Call n t) (u : ¬Close (buyer n) t)
    (bad : ¬Nine P t) : ∃ j, Live P n j := by
  obtain ⟨j,v,f⟩:=reach inv h u bad
  by_cases q : Low depth j
  · exact ⟨j,⟨q,.inl v⟩,f⟩
  have g : ¬Close (buyer n) j := fun x => f (pay j x).mp
  obtain ⟨i,b,r⟩:=PowerNineLevel.reduce inv q f
  exact ⟨i,(PowerNineTwo.auxiliary v g q b).1,r⟩

theorem least (inv : Inv P) (pay : Pays P n) (w : ∃ i, Live P n i) :
    ∃ t, First P n t := by
  classical
  let t:=Nat.find w
  have p : Live P n t := Nat.find_spec w
  have e (i : ℕ) (lt : i<t) (v : Ready n i) : Up P i := by
    rcases v with v|v
    · by_contra z
      exact Nat.find_min w lt ⟨v,z⟩
    exact (pay i v).mp
  have f : ¬Close (buyer n) t := fun x => p.2 (pay t x).mp
  have g : ¬Covered (Ready n) t := by
    intro y
    obtain ⟨i,_,lt,r,z⟩:=PowerNinePrimitive.reduce inv y p.2
    exact z (e i lt r)
  exact ⟨t,⟨⟨p.1,f,g⟩,p.2,e⟩⟩

theorem flip (i : ℕ) : Up (top P) i ↔ Down P i := by
  unfold Up Down top
  exact not_imp_not

theorem signed (a : Demand (buyer n)) (low : Below rank ReachesOne (buyer n))
    (h : Call n t) (u : ¬Close (buyer n) t) (bad : ¬Nine ReachesOne t) :
    (∃ i, First ReachesOne n i) ∧ (∃ j, First (top ReachesOne) n j) := by
  have p : Pays ReachesOne n := fun _ c => PowerHeightNine.paid invariant a low c
  have q : Pays (top ReachesOne) n := fun i c => not_congr (p i c)
  have g : ¬Nine (top ReachesOne) t := by
    intro y
    exact bad ⟨(not_imp_not.mp y.mpr),(not_imp_not.mp y.mp)⟩
  exact ⟨least invariant p (live invariant p h u bad),
    least (invert invariant) q (live (invert invariant) q h u g)⟩

theorem forward_bad (p : First ReachesOne n t) :
    ReachesOne (unit t) ∧ ¬ReachesOne (9*unit t) := not_imp.mp p.failure

theorem reverse_bad (q : First (top ReachesOne) n s) :
    ReachesOne (9*unit s) ∧ ¬ReachesOne (unit s) :=
  not_imp.mp (fun z => q.failure ((flip _).mpr z))

theorem different (p : First ReachesOne n t) (q : First (top ReachesOne) n s) : t≠s := by
  rintro rfl
  exact (forward_bad p).2 (reverse_bad q).1

theorem both (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ n t s, Demand (buyer n) ∧ Below rank ReachesOne (buyer n) ∧
      First ReachesOne n t ∧ First (top ReachesOne) n s ∧ t≠s ∧
      ¬Hit (buyer n) (9*unit t) ∧ ¬Hit (buyer n) (unit s) := by
  have u : ¬PowerHeightNine.At ReachesOne := fun q =>
    bad (PowerHeightNine.open_steps_iff.mpr q)
  unfold PowerHeightNine.At at u
  push Not at u
  obtain ⟨n,a,low,k,h,v,z⟩:=u
  obtain ⟨⟨i,p⟩,⟨j,q⟩⟩:=signed a low h v z
  exact ⟨n,i,j,a,low,p,q,different p q,
    fun r => (forward_bad p).2 (one a low r),fun r => (reverse_bad q).2 (one a low r)⟩

def Selected (n : ℕ) :=
  (∀ t, Residual n t → ¬Hit (buyer n) (9*unit t) → Up ReachesOne t) ∨
  (∀ s, Residual n s → ¬Hit (buyer n) (unit s) → Down ReachesOne s)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Demand (buyer n) → Below rank ReachesOne (buyer n) → Selected n := by
  constructor
  · intro ok _ _ _
    exact .inl (fun i _ _ => (PowerHeightNine.all_of_open ok i).mp)
  intro h
  by_contra bad
  obtain ⟨n,t,s,a,l,p,q,_,x,y⟩:=both bad
  rcases h n a l with w|w
  · exact p.failure (w t p.residue x)
  exact q.failure ((flip _).mpr (w s q.residue y))

#print axioms one
#print axioms reach
#print axioms live
#print axioms least
#print axioms flip
#print axioms signed
#print axioms forward_bad
#print axioms reverse_bad
#print axioms different
#print axioms both
#print axioms open_steps_iff
end CollatzConjecture.PowerNineOpposite
