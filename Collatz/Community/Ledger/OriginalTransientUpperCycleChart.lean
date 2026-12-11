import Collatz.Community.Ledger.OriginalSignedCycleKernel

/-!
# A repeatable original-pair reduction with a transient upper arm

At the physical negative rational center the lower arm starts on a
328-step cycle and the upper arm enters a disjoint cycle after four
steps. Both laps have 207 odd steps. The row-zero source survives its
whole signed prefix and its first complete lap. A 16-bit certificate
keeps every positive-time upper iterate away from another label's
initial upper throughout the specified dyadic window.
-/
namespace CollatzConjecture.OriginalTransientUpperCycleChart

open Function
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1800

abbrev period : ℕ := 328
abbrev odds : ℕ := 207
abbrev intercept : ℕ := 5798137478771089890566983469318682347483111265007944621261086937090566611187491334477402571053926594
abbrev den : ℕ := 3^odds-2^period

local instance : OriginalSignedCycleKernel.Params := ⟨period,odds,intercept,6,21,0,4⟩
local instance : OriginalSignedCycleKernel.Checked := by constructor <;> decide +kernel
local instance : OriginalSignedCycleKernel.InitialSeparated 16 := ⟨by decide +kernel⟩

def mass (P : ℕ) := den*P+intercept
def Phase (P : ℕ) : Prop := 16∣mass P
def Edge (P C : ℕ) : Prop := 3^odds*C+intercept=2^period*P

theorem phase_pos {P : ℕ} (hp : Phase P) : 0<P := OriginalSignedCycleKernel.phase_pos hp

theorem Edge.centered {P C : ℕ} (edge : Edge P C) : 3^odds*mass C=2^period*mass P :=
  OriginalSignedCycleKernel.Edge.centered edge

theorem Edge.deeper {P C n : ℕ} (edge : Edge P C) (near : 2^n∣mass P) :
    2^(n+period)∣mass C := OriginalSignedCycleKernel.Edge.deeper edge near

theorem Edge.phase {P C : ℕ} (edge : Edge P C) (near : Phase P) : Phase C :=
  OriginalSignedCycleKernel.Edge.phase edge near

theorem Edge.lower {P C : ℕ} (edge : Edge P C) (phase : Phase P) : T^[328] C=P :=
  OriginalSignedCycleKernel.Edge.lower edge phase

theorem Edge.upper {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    T^[332] (OriginalSinglePairReduction.upper C)=T^[4] (OriginalSinglePairReduction.upper P) :=
  OriginalSignedCycleKernel.Edge.upper edge phase

theorem Edge.source_return {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    T^[334] (rowSource C)=T^[6] (rowSource P) := OriginalSignedCycleKernel.Edge.source_return edge phase

theorem Edge.source_head {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    ∀ i≤334,rowSource C≤T^[i] (rowSource C) := OriginalSignedCycleKernel.Edge.source_head edge phase

theorem source_head {P n : ℕ} (near : 2^n∣mass P) :
    ∀ i≤n+2,rowSource P≤T^[i] (rowSource P) := OriginalSignedCycleKernel.source_head near

def signedNumerator (high : Bool) (i : ℕ) := OriginalSignedCycleKernel.signedNumerator high i
def signedOdds (high : Bool) (i : ℕ) := OriginalSignedCycleKernel.signedOdds high i

theorem signed_laps (i : ℕ) :
    signedNumerator false (i+period)=signedNumerator false i ∧
    signedOdds false (i+period)=signedOdds false i+odds ∧
    signedNumerator true (4+i+period)=signedNumerator true (4+i) ∧
    signedOdds true (4+i+period)=signedOdds true (4+i)+odds := by
  have h:=OriginalSignedCycleKernel.signed_laps i
  change signedNumerator false ((0+i)+period)=signedNumerator false (0+i) ∧
    signedOdds false ((0+i)+period)=signedOdds false (0+i)+odds ∧
    signedNumerator true (4+i+period)=signedNumerator true (4+i) ∧
    signedOdds true (4+i+period)=signedOdds true (4+i)+odds at h
  simpa only [Nat.zero_add] using h

theorem signed_separate (i j : ℕ) :
    ¬signedNumerator false i ≡ signedNumerator true j [MOD 2^21] := OriginalSignedCycleKernel.signed_separate i j

theorem no_meeting {P h : ℕ} (hp : 0<P) (near : 2^(h+21)∣mass P) :
    ∀ i≤h,∀ j≤h,T^[i] P≠T^[j] (upper P) := OriginalSignedCycleKernel.no_meeting hp near

theorem no_upper_return {C P h : ℕ} (cp : 0<C) (pp : 0<P)
    (nearC : 2^(h+16)∣mass C) (nearP : 2^16∣mass P) :
    ∀ j, 0<j → j≤h → T^[j] (upper C)≠upper P :=
  OriginalSignedCycleKernel.no_upper_return cp pp nearC nearP

/-- The negative reference is on the original row-zero profile. -/
theorem fixed_profile : (den*10+intercept)%144=0 ∧ den.Coprime 144 := by decide +kernel

#print axioms Edge.lower
#print axioms Edge.upper
#print axioms source_head
#print axioms no_meeting
#print axioms no_upper_return
end CollatzConjecture.OriginalTransientUpperCycleChart
