import Collatz.Community.Ledger.OriginalTransientUpperCycleChart
import Collatz.Community.Ledger.OriginalSeparatedCycleBlocks

/-! # Separated sparse descents with the lower arm returning literally

Every 328-step lower lap lands at the preceding parent's starting
value. The upper arms reach a shared value after four further steps.
All labels retain the independent separation square and the terminal
is genuinely fourth-residual. -/
namespace CollatzConjecture.OriginalTransientUpperCycleTerminal

open Function Filter
open OriginalSeparatedCycleBlocks (Parameters Certified)
open OriginalSinglePairReduction (upper)
open OriginalCenteredReturnFamily (members)
open WidePaidEnumeration (count)
open WidePaidDiophantine (CZRational23)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600

abbrev data : Parameters :=
  ⟨OriginalTransientUpperCycleChart.period,OriginalTransientUpperCycleChart.odds,OriginalTransientUpperCycleChart.intercept,21⟩

theorem certified : Certified data 0 4 where
  loss := by decide
  expands := by decide +kernel
  ceiling := by decide +kernel
  intercept_bound := by decide +kernel
  binary_unit := by decide +kernel
  binary_ten := by change 2^4∣data.mass 10;decide +kernel
  admitted := data.admitted_of_residues (by decide +kernel) (by decide +kernel)
  lower := fun edge ph=>OriginalTransientUpperCycleChart.Edge.lower edge ph
  upper_return := fun edge ph=>OriginalTransientUpperCycleChart.Edge.upper edge ph
  raw_prefix := fun near=>OriginalTransientUpperCycleChart.source_head near
  separation := fun pos near=>OriginalTransientUpperCycleChart.no_meeting pos near

abbrev Node := OriginalSeparatedCycleBlocks.Node data
abbrev Run := OriginalSeparatedCycleBlocks.Run data
abbrev Family := OriginalSeparatedCycleBlocks.Family data
abbrev Joint := OriginalSeparatedCycleBlocks.Joint data

/-- For positive observed clocks the upper orbit cannot land directly on
another physical label's initial upper value. -/
theorem Node.no_upper_return {G H C P j : ℕ} (source : Node H C) (target : Node G P)
    (pos : 0<j) (early : j ≤ max H ((C.log2+1)/3)) : T^[j] (upper C)≠upper P :=
  OriginalTransientUpperCycleChart.no_upper_return
    ((by decide : 0<154).trans_le source.large) ((by decide : 0<154).trans_le target.large)
    ((pow_dvd_pow 2 (Nat.add_le_add_left (by decide : 16 ≤ 21) _)).trans source.address)
    ((pow_dvd_pow 2 (by omega : 16 ≤ max G ((P.log2+1)/3)+21)).trans target.address) j pos early

theorem Run.lower {H k P Z : ℕ} (way : Run H k P Z) : T^[328*k] Z=P :=
  OriginalSeparatedCycleBlocks.Run.lower_clock certified way

theorem Run.upper {H k P Z : ℕ} (way : Run H k P Z) : T^[328*k+4] (upper Z)=T^[4] (upper P) :=
  OriginalSeparatedCycleBlocks.Run.upper_clock certified way

/-- A nonempty run ends at a strictly smaller original sparse rank. -/
theorem Run.rank {H k P Z : ℕ} (way : Run H (k+1) P Z) : V Z<V P :=
  way.strict_rank certified

theorem share (cz : CZRational23) (k H : ℕ) :
    Tendsto (fun m=>((members 10 (Family k H) (Joint k H) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalSeparatedCycleBlocks.share certified cz k H

/-- The terminal is genuinely fourth-residual. Every label, including
the outer parent, carries the original sparse rank and the independent
ordinary separation square in `Node.separated`. -/
theorem cofinal (cz : CZRational23) (k H L : ℕ) :
    ∃ P Z, L<Z ∧ Run H k P Z ∧ Residual4 Z :=
  OriginalSeparatedCycleBlocks.cofinal certified cz k H L

#print axioms Node.no_upper_return
#print axioms certified
#print axioms share
#print axioms cofinal
end CollatzConjecture.OriginalTransientUpperCycleTerminal
