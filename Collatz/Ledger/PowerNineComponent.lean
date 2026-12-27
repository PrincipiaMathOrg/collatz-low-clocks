import Collatz.Ledger.PowerNineBoth

/-!
# Two least opposite failures for any prescribed invariant label

Choose a buyer where the given label changes, minimizing its actual
rank. Both signed witnesses use that buyer and that label throughout.
-/
namespace CollatzConjecture.PowerNineComponent
open PowerHeightNineReverse (unit Up Down)
open PowerHeightNine (Call Close)
open PowerHeightNineTable (Nine)
open PowerNineOpposite (First Pays)
open PowerNinePrimitive (Ready)
open PowerPairTransfer (Inv)
open PowerHeightBand (Hit)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (Demand rank)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Valid)
open ThreeLowPairRank (Q)
open PowerBoundaryBasin (top invert)
open Row314PositiveFloor (line)
open PowerNineBoth (Join Cross Same Pair)
set_option maxHeartbeats 124000000
set_option maxRecDepth 118000
set_option exponentiation.threshold 12000

variable {n t s i u v x B : ℕ} {P : ℕ → Prop}

theorem select (inv : Inv P) (p1 : P 1) (pos : 0<x) (bad : ¬P x) :
    ∃ n, Demand (buyer n) ∧ Below rank P (buyer n) ∧ ¬Q P (buyer n) := by
  classical
  have ex : ∃ r, ∃ c, Valid c ∧ rank c=r ∧ ¬Q P c := by
    by_contra h
    have all (c : ℕ) (a : 0<c) (b : c%9=1) : Q P c := by
      by_contra f
      exact h ⟨_,c,⟨a,b⟩,rfl,f⟩
    have eq:=Row314GlobalLinearPrice.compare (W:=id) (A:=1) (N:=x) (B:=1*(196609*x)) inv
      (fun k => by simp) (by decide) (le_refl _) (fun c a b _ => all c a b)
      (show 0<1 by decide) pos pos (le_refl x)
    exact bad (eq.mp p1)
  obtain ⟨c,w,e,z⟩:=Nat.find_spec ex
  have l : Below rank P c := by
    intro k a b lt
    by_contra f
    exact Nat.find_min ex (lt.trans_eq e) ⟨k,⟨a,b⟩,rfl,f⟩
  have d:=PowerThirtySecondRank.exact_demand.mp ⟨w,P,inv,l,z⟩
  have r:=PowerThirtySecondRank.residue (PowerThirtySecondRank.exact_demand.mpr d)
  obtain ⟨j,rfl⟩ : ∃ j, c=buyer j := ⟨c/18432,by unfold buyer;omega⟩
  exact ⟨j,d,l,z⟩

theorem bound (inv : Inv P) (p1 : P 1) (pos : 0<x) (bad : ¬P x)
    (d : Demand B) (l : Below rank P B) : B<2^4700*x := by
  by_contra! u
  have h:=PowerHeightFloor.compare inv d l u (show 0<1 by decide) pos pos (le_refl _)
  exact bad (h.mp p1)

theorem needed (inv : Inv P) (d : Demand (buyer n)) (l : Below rank P (buyer n))
    (f : ¬Q P (buyer n)) :
    ∃ k, Call n k ∧ ¬Close (buyer n) k ∧ ¬Nine P k := by
  by_contra v
  apply f
  apply (PowerThirtySecondRank.normalize inv n).mpr
  apply PowerHeightSlice.solve inv d l
  apply PowerHeightNine.solve inv d l
  intro j a r
  by_contra m
  exact v ⟨j,a,r,m⟩

theorem one (inv : Inv P) (p1 : P 1) (a : Demand (buyer n)) (low : Below rank P (buyer n))
    (h : Hit (buyer n) x) : P x := by
  obtain ⟨k,y,e,p,r⟩:=h
  have l:=line inv k x
  rw [e] at l
  have g:=PowerHeightFloor.compare inv a low r p (le_refl _)
    (show 0 < (1:ℕ) by decide) p
  exact l.mpr (g.mpr p1)

theorem signed (inv : Inv P) (a : Demand (buyer n)) (low : Below rank P (buyer n))
    (h : Call n t) (u : ¬Close (buyer n) t) (bad : ¬Nine P t) :
    (∃ i, First P n i) ∧ (∃ j, First (top P) n j) := by
  have p : Pays P n := fun _ c => PowerHeightNine.paid inv a low c
  have q : Pays (top P) n := fun i c => not_congr (p i c)
  have g : ¬Nine (top P) t := by
    intro y
    exact bad ⟨(not_imp_not.mp y.mpr),(not_imp_not.mp y.mp)⟩
  exact ⟨PowerNineOpposite.least inv p (PowerNineOpposite.live inv p h u bad),
    PowerNineOpposite.least (invert inv) q (PowerNineOpposite.live (invert inv) q h u g)⟩

theorem forward_bad (p : First P n t) :
    P (unit t) ∧ ¬P (9*unit t) := not_imp.mp p.failure

theorem reverse_bad (q : First (top P) n s) :
    P (9*unit s) ∧ ¬P (unit s) :=
  not_imp.mp (fun z => q.failure ((PowerNineOpposite.flip _).mpr z))

theorem different (p : First P n t) (q : First (top P) n s) : t≠s := by
  rintro rfl
  exact (forward_bad p).2 (reverse_bad q).1

theorem least (inv : Inv P) (a : First P n t) (b : First (top P) n s) :
    ¬Cross (Ready n) (min t s) := by
  have bad : ¬Same P (min t s) := by
    rcases le_total t s with h|h
    · rw [min_eq_left h]
      exact fun p => a.failure p.mp
    rw [min_eq_right h]
    exact fun p => b.failure ((PowerNineOpposite.flip _).mpr p.mpr)
  intro g
  obtain ⟨j,_,h,r,q⟩:=PowerNineBoth.reduce inv g bad
  exact q ⟨a.earlier j (lt_min_iff.mp h).1 r,
    (PowerNineOpposite.flip _).mp (b.earlier j (lt_min_iff.mp h).2 r)⟩

theorem sound (inv : Inv P) (p : P 1) (d : Demand (buyer n)) (h : Below rank P (buyer n))
    (a : First P n t) (b : First (top P) n s)
    (j : Join n t s u v) : P u → P v := by
  induction j with
  | @meet x y i j e =>
    have p:=line inv i x
    rw [e] at p
    exact fun g => (line inv j y).mpr (p.mp g)
  | paid w => exact fun _ => one inv p d h w
  | low p q w => exact (h _ p q w).mp
  | lowBack p q w => exact (h _ p q w).mpr
  | up r w => exact a.earlier _ w r
  | down r w => exact (PowerNineOpposite.flip _).mp (b.earlier _ w r)
  | link _ _ i j => exact fun x => j (i x)

theorem forced (inv : Inv P) (p1 : P 1) (d : Demand (buyer n))
    (h : Below rank P (buyer n)) (f : ¬Q P (buyer n)) :
    ∃ t s, Pair n t s ∧ First P n t ∧ First (top P) n s := by
  obtain ⟨k,c,u,z⟩:=needed inv d h f
  obtain ⟨⟨t,a⟩,⟨s,b⟩⟩:=signed inv d h c u z
  refine ⟨t,s,⟨a.residue,b.residue,different a b,
    fun r => (forward_bad a).2 (one inv p1 d h r),
    fun r => (reverse_bad b).2 (one inv p1 d h r),least inv a b,?_⟩,a,b⟩
  intro i j p q e
  have g : P i := by
    rcases p with rfl|rfl
    · exact (forward_bad a).1
    exact (reverse_bad b).1
  have k:=sound inv p1 d h a b e g
  rcases q with rfl|rfl
  · exact (forward_bad a).2 k
  exact (reverse_bad b).2 k

#print axioms select
#print axioms bound
#print axioms needed
#print axioms one
#print axioms signed
#print axioms forward_bad
#print axioms reverse_bad
#print axioms different
#print axioms least
#print axioms sound
#print axioms forced
end CollatzConjecture.PowerNineComponent
