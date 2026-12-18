import Collatz.Ledger.PowerHeightSliceTable
import Collatz.Ledger.PowerHeightBand
import Collatz.Ledger.PowerThirtySecondRank

/-!
# Height-one comparisons on a single progression at the original buyer

At every actual buyer use the direct table. Its surviving calls
include earlier seeds and actual calls of the 32-level reduction.
Every added call is strictly below a selected one and keeps its residue.
-/
namespace CollatzConjecture.PowerHeightSlice
open PowerOneHeight (After)
open PowerPairTransfer (Inv)
open PowerHeightBand (Live Need Remaining index)
open PowerHeightSliceTable (Source)
open PowerThirtySecondRank (rank Demand)
open Row314CommonRank (Below)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 96000000
set_option maxRecDepth 95000
set_option exponentiation.threshold 8192

abbrev buyer (n : ℕ) := 7570+18432*n
variable {n q : ℕ} {P : ℕ → Prop}

theorem bounds {t : ℕ} (h : Need (Source n) t) :
    2 < index t ∧ index t%16=2 ∧ index t < 62224*buyer n := by
  have r:=PowerHeightBand.bounds (k:=62224*buyer n)
    (fun _ v => ⟨(PowerHeightSliceTable.bounds v).1,(PowerHeightSliceTable.bounds v).2.2⟩) h
  have e:=PowerHeightBand.even (fun _ v => (PowerHeightSliceTable.bounds v).2.1) h
  unfold index at *
  omega

theorem solve (inv : Inv P) (a : Demand (buyer n)) (low : Below rank P (buyer n))
    (ok : Remaining (buyer n) (Source n) P) : PowerThirtySecondRank.Test P n := by
  apply PowerHeightSliceTable.solve inv
  refine PowerHeightBand.solve inv a low ?_ ok
  intro q h
  have v:=(PowerHeightSliceTable.bounds h).2.1
  omega

def At (P : ℕ → Prop) :=
  ∀ n, Demand (buyer n) → Below rank P (buyer n) → Remaining (buyer n) (Source n) P

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ At ReachesOne := by
  constructor
  · intro ok n _ _ t _ _
    exact PowerHeightReduction.line_iff.mp ok _ (by unfold index;omega)
  intro ok
  apply PowerThirtySecondRank.open_steps_iff.mpr
  intro d demand low
  have e:=PowerThirtySecondRank.residue (PowerThirtySecondRank.exact_demand.mpr demand)
  obtain ⟨j,rfl⟩ : ∃ j,d=buyer j := ⟨d/18432,by unfold buyer;omega⟩
  apply (PowerThirtySecondRank.normalize invariant j).mpr
  exact solve invariant demand low (ok j demand low)

def Required (q : ℕ) :=
  ∃ n t, Demand (buyer n) ∧ Live (buyer n) (Source n) t ∧ q=index t

theorem required_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ q, Required q → After ReachesOne q := by
  constructor
  · rintro ok q ⟨n,t,_,_,rfl⟩
    exact PowerHeightReduction.line_iff.mp ok _ (by unfold index;omega)
  intro h
  apply open_steps_iff.mpr
  intro n live _ t hit _
  exact h _ ⟨n,t,live,hit,rfl⟩

theorem line_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, 0 < t → After ReachesOne (2+16*t) := by
  constructor
  · intro ok t p
    exact PowerHeightReduction.line_iff.mp ok _ (by omega)
  intro h
  apply required_iff.mpr
  rintro q ⟨n,j,_,hit,rfl⟩
  have b:=bounds hit.1
  obtain ⟨t,p,e⟩ : ∃ t, 0 < t ∧ index j=2+16*t := ⟨index j/16,by omega,by omega⟩
  rw [e]
  exact h t p

theorem normalized_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ t, 0 < t → PowerPairTransfer.Test PowerHeightSliceTable.second ReachesOne t := by
  rw [line_iff]
  exact forall_congr' fun t => imp_congr_right fun _ => PowerHeightSliceTable.normalize invariant t

#print axioms bounds
#print axioms solve
#print axioms open_steps_iff
#print axioms required_iff
#print axioms line_iff
#print axioms normalized_iff
end CollatzConjecture.PowerHeightSlice
