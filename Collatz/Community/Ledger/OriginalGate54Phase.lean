import Collatz.Community.Ledger.OriginalGate54BothGrades
import Collatz.Community.Ledger.OriginalGate54Strict
namespace CollatzConjecture.OriginalGate54Phase
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
open Finset
open FundedPopulationStrip (b)
open OriginalGate54Population (chosen lowP)
open AllDyadicPhysicalGates (gate)

theorem old_phase {B q : ℕ} (large : 24≤q) (paid : OriginalGate54Payment.Buy B (gate q)) :
    FundedPopulationCompanion.Buy B (gate q) ↔ q%122472=53773 := by
  unfold FundedPopulationCompanion.Buy OriginalGate54Payment.Buy at *
  rw [OriginalGate54Payment.gate_index large] at *
  have cap:=(Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) large)
  exact ⟨fun p=>p.2.1,fun phase=>⟨rfl,phase,by omega⟩⟩

theorem prior_upper {m v : ℕ} (pos : 0 < m) (hv : v∈FundedPopulationHorizon.good m)
    (upper : chosen m v=lowP m+1) :
    gate (lowP m+1)∈FundedPopulationCompanion.frontier (b m v) ↔ m%81≠35 := by
  have p:=OriginalGate54Strict.population pos hv
  rw [upper] at p
  have formula:=OriginalGate54Population.exponent m
  have phase:=old_phase (by omega : 24≤lowP m+1) p.2.1
  have cut : (lowP m+1)%122472=53773 ↔ m%81=35 := by omega
  exact ⟨fun h bad=>(mem_filter.mp h).2 (phase.mpr (cut.mpr bad)),
    fun off=>mem_filter.mpr ⟨p.1,fun h=>off (cut.mp (phase.mp h))⟩⟩

theorem strict_pair {m : ℕ} (pos : 0 < m) : ∃ l h,
    gate (lowP m)∈FundedPopulationCompanion.frontier (b m l) ∧
    gate (lowP m)∉OriginalGate54Payment.frontier (b m l) ∧
    (gate (lowP m+1)∈FundedPopulationCompanion.frontier (b m h) ↔ m%81≠35) ∧
    gate (lowP m+1)∉OriginalGate54Payment.frontier (b m h) := by
  obtain ⟨l,gl⟩:=OriginalGate54EveryGrade.every pos
  obtain ⟨_,h,_,gh,_,ch⟩:=OriginalGate54BothGrades.both_grades pos
  obtain ⟨prev,now⟩:=OriginalGate54Strict.strict_lower pos gl
  have upper:=OriginalGate54Strict.population pos gh
  rw [ch] at upper
  exact ⟨l,h,prev,now,prior_upper pos gh ch,upper.2.2⟩
#print axioms strict_pair
end CollatzConjecture.OriginalGate54Phase
