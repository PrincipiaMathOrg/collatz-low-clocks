import Collatz.Ledger.PowerBoundaryBasin
import Collatz.Ledger.PowerBoundaryReciprocal

/-!
# Two one-way reciprocal criteria for the ordinary Collatz conjecture

For either choice of orientation at 1+729u and 2+729u, summability
of the reciprocals of all positive failures suffices. The two orientations
are alternatives. No estimate on the size of either sum is assumed
in any of the finite counting lemmas.
-/
namespace CollatzConjecture.PowerBoundarySummable
open PowerBoundaryMeans (Small)
open PowerBoundaryVariation (D)
open PowerBoundaryQuartet (mark total changeAt edge line)
open PowerBoundaryCollect (losses changes)
open PowerBoundaryBasin (top invert basin)
open PowerBoundaryReciprocal (reciprocal)
open PowerBoundaryLinks (Loss)
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 58000

def label (reverse : Bool) := if reverse then top ReachesOne else ReachesOne
def fails (reverse : Bool) := Loss 729 (label reverse)

theorem forward (u : ℕ) : fails false u ↔
    0<u ∧ ReachesOne (1+729*u) ∧ ¬ReachesOne (2+729*u) := by
  simp [fails,label,Loss,not_imp]

theorem backward (u : ℕ) : fails true u ↔
    0<u ∧ ReachesOne (2+729*u) ∧ ¬ReachesOne (1+729*u) := by
  simp [fails,label,Loss,top,not_imp,and_comm]

theorem stable (r : Bool) : Inv (label r) := by
  cases r
  · exact invariant
  exact invert invariant

theorem same (r : Bool) : D (label r)=D ReachesOne := by
  cases r
  · rfl
  have e : changeAt (label true)=changeAt ReachesOne := by
    funext i
    have e (a b : Prop) : (¬a↔¬b) ↔ (a↔b) := by tauto
    simp [changeAt,edge,line,label,top,e]
  unfold D
  rw [e]

theorem constant (h : NoNontrivialCycle ∧ NoDivergentOrbit) (r : Bool) (u : ℕ) :
    ¬fails r u := by
  have a:=collatz_of_open_steps h.1 h.2 (1+729*u) (by omega)
  have b:=collatz_of_open_steps h.1 h.2 (2+729*u) (by omega)
  change ReachesOne (1+729*u) at a
  change ReachesOne (2+729*u) at b
  cases r
  · rw [forward]
    exact fun e => e.2.2 b
  rw [backward]
  exact fun e => e.2.2 a

theorem scaled_iff (r : Bool) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Small (losses (label r)) := by
  constructor
  · intro h
    have z (n : ℕ) : losses (label r) n=0 := by
      change PowerBoundaryCollect.tally (fails r) n=0
      rw [PowerBoundaryCollect.as_card]
      simp [constant h r]
    have y : PowerBoundaryMeans.mass (losses (label r))=0 := by
      funext j
      simp [PowerBoundaryMeans.mass,z]
    rw [PowerBoundaryMeans.Small,y]
    exact summable_zero
  intro s
  have v:=changes (stable r) s
  rw [same] at v
  apply PowerBoundaryFrequency.exact_iff.mpr
  intro u _ _
  exact basin v _ (by omega)

theorem open_steps_iff (r : Bool) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Summable (reciprocal (fails r)) := by
  constructor
  · intro h
    have z : reciprocal (fails r)=0 := by
      funext i
      simp [reciprocal,mark,constant h r]
    rw [z]
    exact summable_zero
  exact fun s => (scaled_iff r).mpr (PowerBoundaryReciprocal.small s)

theorem forced (r : Bool) (n : ℕ) (pos : 0<n) (bad : ¬ReachesOne n) :
    ¬Summable (reciprocal (fails r)) := by
  intro s
  obtain ⟨a,b⟩:=(open_steps_iff r).mpr s
  exact bad (collatz_of_open_steps a b n pos)

#print axioms forward
#print axioms backward
#print axioms stable
#print axioms same
#print axioms constant
#print axioms scaled_iff
#print axioms open_steps_iff
#print axioms forced
end
end CollatzConjecture.PowerBoundarySummable
