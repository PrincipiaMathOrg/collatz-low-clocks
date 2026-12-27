import Collatz.Ledger.PowerNineComponent
import Collatz.Community.Ledger.TriplingRankWall

/-!
# Opposite failures whose two targets physically meet

Use the complement of a single component as the invariant label, with
its own least price of failure. This need not be the least price at
which the reachability label fails. Each nontrivial component yields
a pair at one buyer. Both targets are in that component.
-/
namespace CollatzConjecture.PowerNineGather
open PowerHeightNineReverse (unit)
open PowerHeightSlice (buyer)
open PowerThirtySecondRank (Demand rank)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open LinkReachWall (Meets meets_refl meets_symm meets_trans)
open TriplingRankWall (meets_label meets_invariant)
open PowerNineBoth (Pair Join)
open PowerNineOpposite (First)
open PowerBoundaryBasin (top invert)
open PowerNineComponent (forward_bad reverse_bad)
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 124000000
set_option maxRecDepth 125000
set_option exponentiation.threshold 12000

variable {n t s m x y : ℕ}

def Minimum (m : ℕ) := 1 < m ∧ ∀ y, 0 < y → Meets m y → m ≤ y
abbrev outside (m : ℕ) := top (Meets m)

theorem minimum (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ m, Minimum m := by
  classical
  have h : ∃ j, 0 < j ∧ ¬ReachesOne j := by
    by_contra f
    apply bad
    apply open_steps_of_collatz
    intro j p
    by_contra e
    exact f ⟨j,p,e⟩
  obtain ⟨a,b⟩:=Nat.find_spec h
  refine ⟨Nat.find h,?_,?_⟩
  · have e : Nat.find h≠1 := by
      intro r
      rw [r] at b
      exact b ⟨0,rfl⟩
    omega
  intro y p j
  apply Nat.find_min' h
  exact ⟨p,fun g => b ((meets_label invariant j).mpr g)⟩

theorem inside (h : Minimum m) : outside m 1 ∧ ¬outside m m :=
  ⟨fun e => (not_le.mpr h.1) (h.2 1 (by decide) e),fun e => e (meets_refl m)⟩

theorem persist (h : Minimum m) (p : 0 < x) (a : Meets m x) (k : ℕ) :
    m ≤ shortcutStep^[k] x :=
  h.2 _ (PowerHitMoment.pos p k)
    (meets_trans a (show Meets x (shortcutStep^[k] x) from ⟨k,0,rfl⟩))

structure Gathered (m n t s : ℕ) : Prop where
  root : Minimum m
  demand : Demand (buyer n)
  low : Below rank (outside m) (buyer n)
  split : ¬Q (outside m) (buyer n)
  pair : Pair n t s
  forward : First (outside m) n t
  backward : First (top (outside m)) n s
  upper : buyer n < 2^4700*m

theorem gather (h : Minimum m) : ∃ n t s, Gathered m n t s := by
  have inv : Inv (outside m) := invert (meets_invariant m)
  obtain ⟨a,b⟩:=inside h
  have p : 0 < m := lt_trans (by decide) h.1
  obtain ⟨j,d,l,f⟩:=PowerNineComponent.select inv a p b
  obtain ⟨t,s,e,u,v⟩:=PowerNineComponent.forced inv a d l f
  exact ⟨j,t,s,h,d,l,f,e,u,v,PowerNineComponent.bound inv a p b d l⟩

theorem targets (g : Gathered m n t s) :
    Meets m (9*unit t) ∧ Meets m (unit s) ∧ ¬Meets m (unit t) ∧ ¬Meets m (9*unit s) := by
  obtain ⟨a,b⟩:=forward_bad g.forward
  obtain ⟨c,d⟩:=reverse_bad g.backward
  exact ⟨not_not.mp b,not_not.mp d,a,c⟩

theorem common (g : Gathered m n t s) : Meets (9*unit t) (unit s) :=
  meets_trans (meets_symm (targets g).1) (targets g).2.1

def Window (m x : ℕ) := x < 2^4880*m ∧ ∀ i, m ≤ shortcutStep^[i] x

theorem window (g : Gathered m n t s) :
    Window m (9*unit t) ∧ Window m (unit s) := by
  have a:=(PowerNinePrimitive.residual_bounds g.pair.left).2
  have b:=(PowerNinePrimitive.residual_bounds g.pair.right).2
  obtain ⟨c,d,_⟩:=targets g
  have z:=g.upper
  refine ⟨⟨?_,persist g.root (by unfold unit;omega) c⟩,
    ⟨?_,persist g.root (by unfold unit;omega) d⟩⟩ <;> omega

theorem forced (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ m n t s, Gathered m n t s ∧ Meets (9*unit t) (unit s) ∧
      Window m (9*unit t) ∧ Window m (unit s) := by
  obtain ⟨m,u⟩:=minimum bad
  obtain ⟨n,t,s,g⟩:=gather u
  exact ⟨m,n,t,s,g,common g,window g⟩

theorem impossible (ok : NoNontrivialCycle ∧ NoDivergentOrbit)
    (p : Pair n t s) : False := by
  have a:=collatz_of_open_steps ok.1 ok.2
  obtain ⟨i,f⟩:=(reachesOne_iff_shortcut (unit t)).mp (a (unit t) (by unfold unit;omega))
  obtain ⟨j,e⟩:=(reachesOne_iff_shortcut (9*unit t)).mp
    (a (9*unit t) (by unfold unit;omega))
  exact p.apart (unit t) (9*unit t) (.inl rfl) (.inl rfl) (.meet (f.trans e.symm))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ n, Demand (buyer n) → ∀ t s, Pair n t s → ¬Meets (9*unit t) (unit s) := by
  constructor
  · exact fun h _ _ _ _ a _ => impossible h a
  intro h
  by_contra bad
  obtain ⟨m,n,t,s,g,v,_⟩:=forced bad
  exact h n g.demand t s g.pair v

theorem restricted_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ m n t s, Gathered m n t s → False := by
  constructor
  · exact fun h _ _ _ _ g => impossible h g.pair
  intro h
  by_contra bad
  obtain ⟨m,n,t,s,g,_⟩:=forced bad
  exact h m n t s g

#print axioms minimum
#print axioms inside
#print axioms persist
#print axioms gather
#print axioms targets
#print axioms common
#print axioms window
#print axioms forced
#print axioms impossible
#print axioms open_steps_iff
#print axioms restricted_iff
end CollatzConjecture.PowerNineGather
