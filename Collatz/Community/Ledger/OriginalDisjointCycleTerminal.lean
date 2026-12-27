import Collatz.Community.Ledger.OriginalDisjointCycleChart
import Collatz.Community.Ledger.OriginalSeparatedCycleBlocks

/-! # Arbitrarily long original sparse descents on two disjoint cycles

Each edge returns the lower component after 292 versus two steps and
the upper component after 290 versus zero. Every label's own lower
and upper orbits remain apart on the full square up to a third of its
binary observation length, and through any prescribed finite clock. -/
namespace CollatzConjecture.OriginalDisjointCycleTerminal

open Function Filter
open private mag num keys mem_keys num_add lap certificate lo_safe word from Collatz.Community.Ledger.OriginalDisjointCycleChart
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
  ⟨OriginalDisjointCycleChart.period,OriginalDisjointCycleChart.odds,OriginalDisjointCycleChart.intercept,22⟩

theorem certified : Certified data where
  loss := by decide
  expands := by decide +kernel
  ceiling := by decide +kernel
  intercept_bound := by decide +kernel
  binary_unit := by decide +kernel
  binary_ten := by change 2^4∣data.mass 10;decide +kernel
  admitted := data.admitted_of_residues (by decide +kernel) (by decide +kernel)
  lower := fun edge ph=>OriginalDisjointCycleChart.Edge.lower edge ph
  upper_return := fun edge ph=>OriginalDisjointCycleChart.Edge.upper edge ph
  raw_prefix := fun near=>OriginalDisjointCycleChart.source_head near
  separation := fun pos near=>OriginalDisjointCycleChart.no_meeting pos near

abbrev Node := OriginalSeparatedCycleBlocks.Node data
abbrev Run := OriginalSeparatedCycleBlocks.Run data
abbrev Family := OriginalSeparatedCycleBlocks.Family data
abbrev Joint := OriginalSeparatedCycleBlocks.Joint data

private theorem eight :
    (keys 291 (mag OriginalDisjointCycleChart.intercept)).all
      (fun x=>decide (x%256≠OriginalDisjointCycleChart.intercept%256))=true := by decide +kernel

private theorem head_apart (j : ℕ) (pos : 0<j) :
    ¬num OriginalDisjointCycleChart.intercept j ≡ OriginalDisjointCycleChart.intercept [MOD 256] := by
  let q:=OriginalDisjointCycleChart.intercept
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases early : j<292
    · have mem:=mem_keys (x:=mag q) (by omega : j-1<291)
      have bit:=of_decide_eq_true (List.all_eq_true.mp eight _ mem)
      rw [Nat.mod_mod_of_dvd _ (by decide : 256∣2^22)] at bit
      have step : num q j=num (mag q) (j-1) := calc
        _ = num q (1+(j-1)) := congrArg (num q) (by omega)
        _ = _ := num_add q 1 (j-1)
      change num q j%256≠q%256
      rwa [step]
    · have lapEq:=(lap certificate.1 (j-292)).1
      rw [show 2+(j-292)+OriginalDisjointCycleChart.period=j by
        dsimp only [OriginalDisjointCycleChart.period];omega] at lapEq
      rw [lapEq]
      exact ih _ (by omega) (by omega)

/-- A positive-time lower orbit cannot land directly on the initial
lower value of another label on this signed address. -/
theorem no_lower_return {C P h : ℕ} (nearC : 2^(h+8)∣OriginalDisjointCycleChart.mass C)
    (nearP : 2^8∣OriginalDisjointCycleChart.mass P) {j : ℕ} (pos : 0<j) (early : j ≤ h) :
    T^[j] C≠P := by
  obtain ⟨w,hw⟩:=nearC
  have shift : OriginalDisjointCycleChart.den*T^[j] C+num OriginalDisjointCycleChart.intercept j ≡ 0 [MOD 256] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [word lo_safe hw (by omega : j ≤ h+8)]
    exact (pow_dvd_pow 2 (by omega : 8 ≤ h+8-j)).trans (dvd_mul_right ..)
  intro hit
  rw [hit] at shift
  exact head_apart j pos (Nat.ModEq.add_left_cancel' _ (shift.trans (Nat.modEq_zero_iff_dvd.mpr nearP).symm))

theorem Node.no_lower_return {G H C P j : ℕ} (source : Node H C) (target : Node G P)
    (pos : 0<j) (early : j ≤ max H ((C.log2+1)/3)) : T^[j] C≠P :=
  OriginalDisjointCycleTerminal.no_lower_return
    ((pow_dvd_pow 2 (Nat.add_le_add_left (by decide : 8 ≤ 22) _)).trans source.address)
    ((pow_dvd_pow 2 (by omega : 8 ≤ max G ((P.log2+1)/3)+22)).trans target.address) pos early

theorem Run.lower {H k P Z : ℕ} (way : Run H k P Z) : T^[290*k+2] Z=T^[2] P :=
  OriginalSeparatedCycleBlocks.Run.lower certified way

theorem Run.upper {H k P Z : ℕ} (way : Run H k P Z) : T^[290*k] (upper Z)=upper P :=
  OriginalSeparatedCycleBlocks.Run.upper certified way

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

#print axioms Node.no_lower_return
#print axioms certified
#print axioms share
#print axioms cofinal
end CollatzConjecture.OriginalDisjointCycleTerminal
