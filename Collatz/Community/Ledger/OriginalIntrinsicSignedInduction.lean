import Collatz.Community.Ledger.OriginalIntrinsicSignedReductions
import Collatz.Community.Ledger.OriginalDisjointCycleOrientation

/-! # Eliminating the two intrinsic congruence tests from the original induction

One actual cheaper gate discharges either congruence at both project
ranks. In the original induction the corresponding sparse parents may
also be dropped from later finite gate lists. Residual terminals on
both types of chain persist above every cutoff after this deletion.
-/
namespace CollatzConjecture.OriginalIntrinsicSignedInduction

open Function
open OriginalIntrinsicSignedReductions (Family Active Binary)
open OriginalSinglePairReduction (Invariant Q Coupled)
open OriginalRemainingPairAlternative (Single Complete Total)
open OriginalRepeatableChainRanks (price)
open OriginalSeparatedCycleBlocks (Run)
open OriginalFiniteGateReduction (Earlier)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open OriginalGateSubstitution (remainingGates)
open WidePaidDiophantine (CZRational23)
open private solved from Collatz.Community.Ledger.OriginalRepeatableOriginalPairs
set_option Elab.async false
set_option maxRecDepth 12000

def NewlySolved (P : ℕ) : Prop := S P ∧ ∃ b, Active b P
def Removed (P : ℕ) : Prop := OriginalRepeatableOriginalPairs.Removed P ∨ NewlySolved P
def Remaining (P : ℕ) : Prop := Residual4 P ∧ ¬Removed P

theorem earlier {P : ℕ} (known : NewlySolved P) :
    ∃ C, Earlier V P C ∧ Earlier price P C ∧ Coupled P C := by
  obtain ⟨s,b,active⟩:=known
  obtain ⟨C,_,_,e,_,p,contact⟩:=OriginalIntrinsicSignedReductions.single active s
  exact ⟨C,e,⟨e.1,e.2.1,p⟩,contact⟩

theorem callback {W : ℕ→ℕ} (rank : W=V ∨ W=price) {P : ℕ} (known : NewlySolved P)
    {I : ℕ→Prop} (inv : Invariant I) (below : TriplingAgreementBelowWith W I P) : Q I P := by
  obtain ⟨C,original,source,link⟩:=earlier known
  have cheap : Earlier W P C := by rcases rank with rfl|rfl <;> assumption
  exact (link.agreement inv).mpr (below C cheap.1 cheap.2.1 cheap.2.2)

private theorem removed_step (P : ℕ) (known : Removed P) (I : ℕ→Prop)
    (inv : Invariant I) (below : TriplingAgreementBelowWith V I P) : Q I P :=
  known.elim (fun old=>solved P old I inv below) (fun fresh=>callback (.inl rfl) fresh inv below)

theorem retained_gates : StepOn Residual4 ↔ ∀ I : ℕ→Prop, Invariant I → ∀ P : ℕ,
    0<P → S P → Remaining P → (∀ C∈remainingGates Removed P, Q I C) → Q I P :=
  OriginalGateSubstitution.reduced_step_iff removed_step Residual4

theorem complete_iff : Complete OriginalRepeatableOriginalPairs.Remaining ↔ Complete Remaining := by
  constructor
  · intro all P pos sparse retained
    exact all P pos sparse ⟨retained.1,fun old=>retained.2 (.inl old)⟩
  · intro rest P pos sparse retained
    by_cases known : NewlySolved P
    · obtain ⟨C,original,_,transport⟩:=earlier known
      exact .inr ⟨C,original,transport⟩
    · exact rest P pos sparse ⟨retained.1,fun removed=>removed.elim retained.2 known⟩

theorem active_of_edge {b : Family} {P C : ℕ} (bin : Binary P) (edge : b.data.Edge P C)
    (child : OriginalIntrinsicAffineChain.Admitted C) : Active b P := by
  apply OriginalIntrinsicSignedReductions.active_iff.mpr
  refine ⟨bin,(OriginalIntrinsicAffineChain.fits_iff ..).mpr ⟨C,child,?_⟩⟩
  change 3^b.data.odds*C+b.data.intercept=2^b.data.period*P at edge
  simpa [OriginalIntrinsicAffineChain.Balance,OriginalIntrinsicAffineChain.offset] using edge.symm

theorem every_root {b : Family} {H k P Z : ℕ} (bin : Binary P) (way : Run b.data H (k+1) P Z) : NewlySolved P := by
  cases way with
  | succ node edge tail =>
    have low:=tail.first.profile
    exact ⟨node.sparse,b,active_of_edge bin edge ⟨tail.first.large,by omega⟩⟩

theorem terminal_retained {Z : ℕ} (old : OriginalRepeatableOriginalPairs.Remaining Z)
    (tern : Z ≡ 10 [MOD 6561]) : Remaining Z := by
  refine ⟨old.1,?_⟩
  rintro (previous|⟨_,b,active⟩)
  · exact old.2 previous
  · exact OriginalIntrinsicSignedReductions.terminal_outside tern b active

/-- Both orientations have arbitrarily deep chains with a discharged
outer label and an actual remaining terminal in the same congruence.
Only the terminal is asserted to be in the historical fourth residual. -/
theorem cofinal (cz : CZRational23) (k H s L : ℕ) : ∃ P X Q Y,
    OriginalDisjointCycleOrientation.Paired (k+1) H (max 8 s) L P X Q Y ∧
    NewlySolved P ∧ NewlySolved Q ∧ Remaining X ∧ Remaining Y := by
  obtain ⟨P,X,Q,Y,h⟩:=OriginalDisjointCycleOrientation.paired cz (k+1) H (max 8 s) L
  have d : 6561 ∣ 3^(max 8 s) := pow_dvd_pow 3 (le_max_left 8 s)
  exact ⟨P,X,Q,Y,h,
    every_root (b:=.p290) (OriginalRepeatableChainRanks.binary290 h.first.first) h.first,
    every_root (b:=.p328) (OriginalRepeatableChainRanks.binary328 h.second.first) h.second,
    terminal_retained h.remaining.1 (h.ternary.1.of_dvd d),
    terminal_retained h.remaining.2 (h.ternary.2.of_dvd d)⟩

theorem induction_iff (previous : Total ↔ Complete OriginalRepeatableOriginalPairs.Remaining) :
    Total ↔ Complete Remaining := previous.trans complete_iff

#print axioms callback
#print axioms retained_gates
#print axioms complete_iff
#print axioms cofinal
end CollatzConjecture.OriginalIntrinsicSignedInduction
