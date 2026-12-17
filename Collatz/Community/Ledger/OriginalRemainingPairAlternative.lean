import Collatz.Community.Ledger.OriginalFiniteGateReduction
import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Ledger.BasinDensityBridge

/-! # The exact induction question for a remaining set of original pairs

For any residual set carrying the original Collatz equivalence, a direct
meeting or one ordinary comparison to a strictly cheaper pair suffices
at every remaining parent. If this program fails globally, there is a
least rank where even all earlier comparisons together leave the two
ordinary components separated.
-/
namespace CollatzConjecture.OriginalRemainingPairAlternative

open Function
open OriginalSinglePairReduction (upper Coupled Q Invariant)
open OriginalParentReturnWords (Meet)
open OriginalFiniteGateReduction (Earlier Linked original)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingMersenneSupport (S)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction

abbrev Total := ∀ n : ℕ, 0<n → ReachesOne n

/-- A direct meeting, or two ordinary connections to one allowed
strictly cheaper original pair, in either orientation. -/
def Single (B : ℕ) : Prop := Meet B (upper B) ∨ ∃ C, Earlier V B C ∧ Coupled B C

theorem Single.step {B : ℕ} (h : Single B) {P : ℕ→Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P B) : Q P B := by
  rcases h with direct|⟨C,⟨pos,phase,cheap⟩,pair⟩
  · exact of_meet inv direct
  · exact (pair.agreement inv).mpr (below C pos phase cheap)

def Complete (R : ℕ→Prop) : Prop := ∀ B : ℕ, 0<B → S B → R B → Single B

theorem Complete.step {R} (h : Complete R) : StepOn R :=
  fun _ inv B pos sparse retained below=>(h B pos sparse retained).step inv below

theorem total_iff_complete {R : ℕ→Prop} (exactResidual : Total ↔ StepOn R) : Total ↔ Complete R := by
  constructor
  · intro all B pos _ _
    have up : 0<upper B := by unfold upper; omega
    obtain ⟨i,lo⟩:=(reachesOne_iff_shortcut B).mp (all B pos)
    obtain ⟨j,hi⟩:=(reachesOne_iff_shortcut (upper B)).mp (all _ up)
    exact Or.inl ⟨i,j,lo.trans hi.symm⟩
  · exact fun complete=>exactResidual.mpr complete.step

def Cut (R : ℕ→Prop) (B : ℕ) : Prop := 0<B ∧ S B ∧ R B ∧
    ¬Linked original (Earlier V B) B (upper B)

private theorem linked_iff_step {R : ℕ→Prop} : StepOn R ↔
    ∀ B : ℕ, 0<B → S B → R B → Linked original (Earlier V B) B (upper B) := by
  constructor
  · intro all B pos sparse r
    exact (OriginalFiniteGateReduction.ranked_iff V B).mp (fun P inv below=>all P inv B pos sparse r below)
  · intro all P inv B pos sparse r below
    exact (OriginalFiniteGateReduction.ranked_iff V B).mpr (all B pos sparse r) P inv below

theorem Cut.no_single {R B} (bad : Cut R B) : ¬Single B := by
  intro one
  exact bad.2.2.2 ((OriginalFiniteGateReduction.ranked_iff V B).mp (fun _ inv below=>one.step inv below))

/-- Minimality concerns the actual original rank, including its tariff
on nonsparse earlier labels. The separating invariant works for every
earlier gate at this parent. -/
theorem least_cut {R : ℕ→Prop} (exactResidual : Total ↔ StepOn R) : ¬Total ↔
    ∃ B : ℕ, Cut R B ∧ ¬Single B ∧ (∀ C : ℕ, Cut R C → V B ≤ V C) ∧
      ∃ P : ℕ→Prop, Invariant P ∧ TriplingAgreementBelowWith V P B ∧ P B ∧ ¬P (upper B) := by
  classical
  constructor
  · intro fails
    have bad : ∃ B, Cut R B := by
      by_contra absent
      apply fails
      apply exactResidual.mpr
      apply linked_iff_step.mpr
      intro B pos sparse r
      exact Classical.byContradiction fun missing=>absent ⟨B,pos,sparse,r,missing⟩
    have levels : ∃ k : ℕ, ∃ B, V B=k ∧ Cut R B := bad.elim (fun B h=>⟨V B,B,rfl,h⟩)
    obtain ⟨B,eqn,h⟩:=Nat.find_spec levels
    have first (C : ℕ) (c : Cut R C) : V B ≤ V C := by
      rw [eqn]
      exact Nat.find_min' levels (show ∃ X, V X=V C ∧ Cut R X from ⟨C,rfl,c⟩)
    exact ⟨B,h,h.no_single,first,OriginalFiniteGateReduction.paper_cut h.2.2.2⟩
  · rintro ⟨B,h,_,_,_⟩ total
    exact h.2.2.2 (linked_iff_step.mp (exactResidual.mp total) B h.1 h.2.1 h.2.2.1)

#print axioms total_iff_complete
#print axioms least_cut
end CollatzConjecture.OriginalRemainingPairAlternative
