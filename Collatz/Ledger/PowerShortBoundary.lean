import Collatz.Ledger.PowerShortWitness

/-!
# Both endpoints at one odd index at the H1 boundary

Preserve both physical budgets and the ordinary and odd minima.
Use the actual odd index when possible. A change of index is needed
only when the ordinary minimum is three times the odd buyer.
The comparisons with valid indices must meet both rank inequalities.
-/
namespace CollatzConjecture.PowerShortBoundary
open PowerShortWitness (Position Missing witness Complete complete)
open PowerTriplingWindow (Joint Test Expensive price)
open PowerTriplingMinimum (Good)
open PowerPhaseBoundary (Demand)
open PowerTradedStage (Source)
open PowerPairTransfer (Inv)
open Row314CriticalTransfer (Active)
open PowerTradedRank (rank)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {d b m u r v w z : ℕ}

structure Place (d b m u z : ℕ) : Prop where
  pos : Position m z
  after : u ≤ z
  change : z=u ∨ (m=3*u ∧ u%8=5 ∧ u<z)
  first : Expensive d b (1+4*z)
  second : Expensive d b (1+8*z)

theorem select (j : Joint d b m u r v w) (t : Test P d b m u r v w) :
    ∃ z, Place d b m u z ∧ Missing P z := by
  have p : P 1 := t.ordinary.earlier _ (by decide) t.ordinary.high
  have f : ¬P (6*u+1) := by rw [Nat.add_comm];exact t.actual.2.1
  have q : ∃ z, Position m z ∧ (z=u ∨ (m=3*u ∧ u%8=5 ∧ u<z)) ∧ Missing P z := by
    by_cases l : P (3*u)
    · have h:=j.left
      have o:=j.odd
      exact ⟨u,⟨j.right,by omega⟩,.inl rfl,o,
        PowerSixTriple.source t.inv p t.inner (by omega),f,l⟩
    obtain ⟨e,k⟩:=t.long l
    obtain ⟨z,s,g⟩:=witness t.inv t.ordinary
    have a:=g.after t.inner
    have c : u≠z := by rintro rfl;exact l g.last
    exact ⟨z,s,.inr ⟨k,e,by omega⟩,g⟩
  obtain ⟨z,s,k,g⟩:=q
  obtain ⟨a,h⟩:=g.directions t.inv
  exact ⟨z,⟨s,g.after t.inner,k,price t.left t.right (fun f => a.2 (f.mp a.1)),
    price t.left t.right (fun f => h.1 (f.mpr h.2))⟩,g⟩

theorem at_active (a : Active rank d) :
    ∃ b m u r v w z, Source d b ∧ Joint d b m u r v w ∧ Place d b m u z ∧
      ∃ P, Test P d b m u r v w ∧ Missing P z ∧ ¬Q P d := by
  obtain ⟨b,m,u,r,v,w,s,j,P,t,f⟩:=PowerTriplingWindow.at_active a
  obtain ⟨z,k,g⟩:=select j t
  exact ⟨b,m,u,r,v,w,z,s,j,k,P,t,g,f⟩

/-- The target here is just the middle. Neither current physical Q is assumed. -/
theorem joint_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b m u r v w z, Demand d → Source d b → Joint d b m u r v w → Place d b m u z →
      ∀ P, Test P d b m u r v w → z%2=1 → P z → P (3*z) → P (6*z+1) := by
  constructor
  · intro ok d b m u r v w z _ _ _ _ P t o a _
    exact (PowerWalkRank.Plan.full ok t.inv (by omega : 0<z) (by omega : 0<6*z+1)).mp a
  intro pay
  apply PowerPhaseBoundary.open_steps_iff.mpr
  intro d a _
  obtain ⟨b,m,u,r,v,w,z,s,j,k,P,t,g,_⟩:=at_active (PowerPhaseBoundary.exact_demand.mpr a)
  exact (g.middle (pay d b m u r v w z a s j k P t g.odd g.start g.last)).elim

def Remaining (K : Prop → Prop) :=
  ∃ m x t z : ℕ, PowerSixBand.First (Good K) m ∧ Position m z ∧ Missing (Good K) z ∧
    m ≤ x ∧ PowerTriplingBand.Near m x ∧ PowerTriplingBand.Pattern (Good K) m ∧
    PowerTriplingBand.Pattern (Good K) x ∧ CatalanDimerPartner.Least K x ∧
    PowerLateMarkers.Separated x ∧ ¬PowerGapThirteen.Long x ∧ ¬PowerGapThirteen.Blocks x ∧
    (collatzStep^[t] x % 8 = 5 ∨ collatzStep^[t] x % 8 = 7) ∧
    ∀ j < t, collatzStep^[j] x % 8 ≠ 5 ∧ collatzStep^[j] x % 8 ≠ 7

theorem exact_remaining (K : Prop → Prop) :
    PowerTriplingMinimum.Remaining K ↔ Remaining K := by
  constructor
  · rintro ⟨m,x,t,h,r⟩
    obtain ⟨z,p,g⟩:=witness (PowerTriplingMinimum.inv K) h
    exact ⟨m,x,t,z,h,p,g,r⟩
  rintro ⟨m,x,t,_,h,_,_,r⟩
  exact ⟨m,x,t,h,r⟩

theorem cycles : NoNontrivialCycle ↔ ¬Remaining (fun b => b) :=
  PowerTriplingMinimum.cycles.trans (not_congr (exact_remaining _))

theorem escape : NoDivergentOrbit ↔ ¬Remaining (fun b => ¬b) :=
  PowerTriplingMinimum.escape.trans (not_congr (exact_remaining _))

theorem by_fate (K : Prop → Prop) : ¬Remaining K ↔ Complete (Good K) := by
  have e : Remaining K ↔ ∃ x, CatalanDimerPartner.Bad K x :=
    (exact_remaining K).symm.trans ((PowerTriplingMinimum.exact_remaining K).symm.trans
      ((PowerGapThirteen.exact_remaining K).symm.trans
        ((PowerLateMarkers.exact_remaining K).symm.trans
          (CatalanDimerPartner.remaining_iff K))))
  constructor
  · intro a v _ _ _
    by_contra f
    exact a (e.mpr ⟨_,(PowerTriplingMinimum.bad_iff (by omega : 0<6*v+1)).mpr f⟩)
  rintro c ⟨_,_,_,z,_,_,g,_⟩
  exact g.middle (c z g.odd g.start g.last)

theorem cycle_test : NoNontrivialCycle ↔ Complete (Good (fun b => b)) :=
  cycles.trans (by_fate _)

theorem divergence_test : NoDivergentOrbit ↔ Complete (Good (fun b => ¬b)) :=
  escape.trans (by_fate _)

#print axioms select
#print axioms at_active
#print axioms joint_iff
#print axioms exact_remaining
#print axioms cycles
#print axioms escape
#print axioms by_fate
#print axioms cycle_test
#print axioms divergence_test
end CollatzConjecture.PowerShortBoundary
