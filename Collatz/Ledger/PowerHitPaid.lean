import Collatz.Ledger.PowerHitBuyer
import Collatz.Ledger.PowerCycleHarmonic

/-!
# The one-way series may retain only quick hits in both arms

This statement does not assume the lower-rank hypothesis. It is
therefore compatible with the unconditional summability of indices
where an actual buyer's interval test fails.
-/
namespace CollatzConjecture.PowerHitPaid
open PowerHitBuyer (Both)
open PowerCycleHarmonic (miss)
open PowerBoundarySummable (label)
open PowerBoundaryReciprocal (reciprocal)
open PowerHeightNineReverse (unit)
open PowerHeightNine (Close)
open PowerThirtySecondRank (rank Demand)
open Row314CommonRank (Below)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Defect (r : Bool) (t : ℕ) := miss (label r) t ∧ Both t

theorem open_steps_iff (r : Bool) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Summable (reciprocal (Defect r)) :=
  (PowerCycleHarmonic.open_steps_iff r).trans PowerHitBuyer.retain

theorem necessary (r : Bool) {n : ℕ} (p : 0<n) (bad : ¬ReachesOne n) :
    ¬ Summable (reciprocal (Defect r)) := by
  intro s
  obtain ⟨a,b⟩:=(open_steps_iff r).mpr s
  exact bad (collatz_of_open_steps a b n p)

theorem labels {r : Bool} {t : ℕ} (h : Defect r t) :
    ¬(ReachesOne (unit t) ↔ ReachesOne (9*unit t)) := by
  intro same
  have m:=h.1.2.2.2
  cases r
  · exact m same.mp
  exact m (not_congr same).mp

theorem at_buyer {r : Bool} {t B : ℕ} (h : Defect r t) (band : unit t < 2^176*B) :
    Close B t ∧ (Demand B → ¬Below rank ReachesOne B) :=
  ⟨PowerHitBuyer.within h.2 band,
    fun d => PowerHitBuyer.lower_failure invariant d band h.2 (labels h)⟩

#print axioms open_steps_iff
#print axioms necessary
#print axioms labels
#print axioms at_buyer
end CollatzConjecture.PowerHitPaid
