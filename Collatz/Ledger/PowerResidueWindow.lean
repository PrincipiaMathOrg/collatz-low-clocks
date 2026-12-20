import Collatz.Ledger.PowerResidueBoundary

/-!
# Two simultaneous finite positive prefixes at an H1 caller

A single invariant witnesses separation at the current buyer and
the matched source. Its first failed doubling at each of depths
three and four must occur in a finite window. The new sufficient
condition uses only the earlier grants at these two indices.
-/
namespace CollatzConjecture.PowerResidueWindow
open PowerResidueBoundary (Depth buyer valid K Need Pair no_pair cut interval)
open PowerOddPrefix (Deal Before)
open PowerTradedRank (rank)
open PowerTradedStage (Source)
open PowerPhaseBoundary (Demand)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 7800000
set_option maxRecDepth 68000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b d s v w x y : ℕ}

structure First (P : ℕ → Prop) (s v : ℕ) : Prop where
  before : Before P s v
  missed : ¬Deal P s v

structure Window (d b s v : ℕ) : Prop where
  need : Need s v
  lower : b < 2^4899*(1+3^s*(2*v))
  upper : v ≤ K s*(9*min b d-1)
  buyer_visits : ¬Pair s v d (9*d-1)
  source_visits : ¬Pair s v b (9*b-1)

theorem first (h : Depth s) (i : Inv P) (p : 0<d) (z : ¬Q P d) :
    ∃ v, First P s v := by
  classical
  have e : ∃ t, ¬Deal P s t := by
    by_contra! g
    have l : Before P s (K s*(9*d-1)+1) := fun x _ => g x
    have b:=Nat.mul_le_mul_left (K s) (by omega : d≤9*d-1)
    exact z ((interval h i l p (by omega)).trans
      (interval h i l (x:=9*d-1) (by omega) (by omega)).symm)
  exact ⟨Nat.find e,fun t b => of_not_not (Nat.find_min e b),Nat.find_spec e⟩

theorem bound (h : Depth s) (i : Inv P) (p : 0<d)
    (l : Before P s v) (z : ¬Q P d) : v ≤ K s*(9*d-1) := by
  by_contra! g
  have b:=Nat.mul_le_mul_left (K s) (by omega : d≤9*d-1)
  exact z ((interval h i l p (by omega)).trans
    (interval h i l (x:=9*d-1) (by omega) (by omega)).symm)

theorem First.window (a : First P s v) (h : Depth s) (m : Source d b) (i : Inv P)
    (l : Below rank P d) (r : Below PowerDoorOrder.rank P b)
    (z : ¬Q P d) : Window d b s v := by
  have f : ¬Q P b := fun ok => z ((m.1.agreement i l r).mpr ok)
  refine ⟨cut h i a.before a.missed,?_,?_,no_pair h i a.before z,no_pair h i a.before f⟩
  · by_contra! c
    apply a.missed
    unfold Deal PowerOddPrefix.F
    exact PowerTradedStage.interval m i r c (by positivity)
      (Nat.add_le_add_left (Nat.mul_le_mul_left (3^s) (by omega : v≤2*v)) _)
      (by positivity) le_rfl
  rcases le_total b d with e|e
  · rw [min_eq_left e]
    exact bound h i m.1.second.1 a.before f
  rw [min_eq_right e]
  exact bound h i m.1.first.1 a.before z

theorem cross (a : First P 3 v) (c : First P 4 w) : v ≤ 3*w := by
  by_contra! e
  have g:=a.before _ e
  unfold Deal PowerOddPrefix.F at g
  apply c.missed
  unfold Deal PowerOddPrefix.F
  rwa [show 3^3*(3*w)=3^4*w by ring,show 3^3*(2*(3*w))=3^4*(2*w) by ring] at g

theorem fronts (m : Source d b) (i : Inv P)
    (l : Below rank P d) (r : Below PowerDoorOrder.rank P b) (z : ¬Q P d) :
    ∃ v w, Window d b 3 v ∧ Window d b 4 w ∧ v ≤ 3*w ∧ First P 3 v ∧ First P 4 w := by
  have h : Depth 3 := .inl rfl
  have k : Depth 4 := .inr rfl
  obtain ⟨v,a⟩:=first h i m.1.first.1 z
  obtain ⟨w,c⟩:=first k i m.1.first.1 z
  exact ⟨v,w,a.window h m i l r z,c.window k m i l r z,cross a c,a,c⟩

theorem at_active (a : Active rank d) :
    ∃ b v w, Source d b ∧ Window d b 3 v ∧ Window d b 4 w ∧ v ≤ 3*w ∧
      ∃ P : ℕ → Prop, Inv P ∧ Below rank P d ∧ Below PowerDoorOrder.rank P b ∧
        First P 3 v ∧ First P 4 w ∧ ¬Q P d := by
  obtain ⟨b,m,_⟩:=PowerTradedStage.source a
  obtain ⟨P,i,l,r,z⟩:=m.1.separated
  obtain ⟨v,w,g,h,c,t,u⟩:=fronts m i l r z
  exact ⟨b,v,w,m,g,h,c,P,i,l,r,t,u,z⟩

/-- Neither current positive comparison is assumed. -/
theorem joint_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b v w, Demand d → Source d b → Window d b 3 v → Window d b 4 w → v ≤ 3*w →
      ∀ P : ℕ → Prop, Inv P → Below rank P d → Below PowerDoorOrder.rank P b →
        (∀ t, t<v → Q P (buyer 3 t)) → (∀ t, t<w → Q P (buyer 4 t)) → Q P d := by
  constructor
  · intro ok d b v w _ m _ _ _ P i _ _ _ _
    have p:=m.1.first.1
    exact PowerWalkRank.Plan.full ok i p (by omega)
  intro close
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d g _
  obtain ⟨b,v,w,m,u,c,h,P,i,l,r,f,k,z⟩:=at_active (PowerPhaseBoundary.exact_demand.mpr g)
  exact (z (close d b v w g m u c h P i l r
    ((PowerResidueBoundary.prefix_iff (.inl rfl) i).mp f.before)
    ((PowerResidueBoundary.prefix_iff (.inr rfl) i).mp k.before))).elim

#print axioms first
#print axioms bound
#print axioms First.window
#print axioms cross
#print axioms fronts
#print axioms at_active
#print axioms joint_iff
end CollatzConjecture.PowerResidueWindow
