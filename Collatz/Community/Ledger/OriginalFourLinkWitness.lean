import Collatz.Community.Ledger.OriginalFourLinkResidual

/-! # A four-call reduction at an actual exceptional index

The parent is twice the index reached after the binary reduction. Its own
adjacent tips first meet at clocks 2986 and 2976. The four-call route has
already connected its successive tips by clock 61. Three helpers have
offset-one meetings. The remaining helper is again exceptional.
-/
namespace CollatzConjecture.OriginalFourLinkWitness

open Function
open ForwardLinkOnEG (G)
open OriginalSinglePairReduction (Invariant)
open OriginalCenteredLinkRelay (parent first second third reduced)
open OriginalCenteredAdjacentResidual (Previous Centered)
open OriginalFourLinkResidual (Family Residual)
open OriginalCenteredReturnWitness (FirstAt)
open private run_eq twenty from Collatz.Community.Ledger.OriginalCenteredReturnWitness
open private cycle from Collatz.Community.Ledger.OriginalOddForwardTransfer
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 1200000

abbrev cofactor : ℕ := 17*2^385
def root := parent cofactor
def child := reduced cofactor

theorem root_form : root=2*(51*2^444-22) := by decide +kernel

private theorem profile :
    T^[2985] (4*root-1)=40 ∧ T^[2975] (8*root-1)=13 ∧
    T^[2984] (4*child-1)=40 ∧ T^[2974] (8*child-1)=13 := by
  simp only [←run_eq]
  decide +kernel

private theorem at_twenty {x y r s : ℕ} (left : T^[r] x=40) (right : T^[s] y=13) :
    FirstAt x y (r+1) (s+1) :=
  OriginalCenteredReturnWitness.of_predecessors twenty
    (by rw [iterate_succ_apply',left];decide) (by rw [iterate_succ_apply',right];decide)
    (by rw [left,right];decide)

theorem firsts : FirstAt (4*root-1) (8*root-1) 2986 2976 ∧
    FirstAt (4*child-1) (8*child-1) 2985 2975 := by
  obtain ⟨a,b,c,d⟩:=profile
  exact ⟨at_twenty a b,at_twenty c d⟩

private theorem member {v j : ℕ} (cls : v%16=4) (unit : ¬3∣v)
    (left : T^[j+10] (4*v-1)=40) (right : T^[j] (8*v-1)=13) : Previous v := by
  refine ⟨⟨by omega,unit,⟨2,v/4,by omega,?_,?_⟩,?_⟩,by omega⟩
  · norm_num;omega
  · norm_num;omega
  · intro t h
    have lo : T^[j+17] (4*v-1)=1 := by
      rw [show j+17=7+(j+10) by omega,iterate_add_apply T 7 (j+10),left];decide
    have hi : T^[j+18] (8*v-1)=2 := by
      rw [Nat.add_comm j 18,iterate_add_apply T 18 j,right];decide
    have lifted:=congrArg (T^[j+17]) h
    rw [←iterate_add_apply,←iterate_add_apply,show j+17+t=t+(j+17) by omega,
      show j+17+(t+1)=t+(j+18) by omega,iterate_add_apply T t (j+17),
      iterate_add_apply T t (j+18),lo,hi] at lifted
    exact cycle t lifted

private theorem center_digit {u : ℕ} (h : Centered u) : u%128=20 := by
  obtain ⟨w,wp,_,eqn⟩:=h
  rw [eqn]
  dsimp only [OriginalCenteredPairAndTowerReturn.label, OriginalCenteredPairAndTowerReturn.stride,
    OriginalCenteredPairAndTowerReturn.center]
  omega

private theorem relay_digit {u : ℕ} (h : Family u) : u%128=84 := by
  obtain ⟨w,wp,_,eqn⟩:=h
  rw [eqn]
  dsimp only [parent,OriginalCenteredLinkRelay.unit]
  omega

/-- The published domain contains both indices. The four-call deletion
removes its parent and leaves this smaller exceptional helper. -/
theorem strict : OriginalCenteredAdjacentResidual.Residual root ∧ ¬Residual root ∧
    Residual child ∧ 0<child ∧ 18*child<root := by
  obtain ⟨a,b,c,d⟩:=profile
  have old : Previous root := member (by decide +kernel) (by decide +kernel) a b
  have oldChild : Previous child := member (by decide +kernel) (by decide +kernel) c d
  have entry : Family root := ⟨cofactor,by decide +kernel,by decide +kernel,rfl⟩
  exact ⟨⟨old,fun h => (by decide +kernel : root%128≠20) (center_digit h)⟩,fun h => h.2 entry,
    ⟨⟨oldChild,fun h => (by decide +kernel : child%128≠20) (center_digit h)⟩,
      fun h => (by decide +kernel : child%128≠84) (relay_digit h)⟩,by decide +kernel,by decide +kernel⟩

/-- At this input three of the four smaller calls have the standard merger. -/
theorem free_helpers :
    T^[561] (4*first cofactor-1)=T^[562] (8*first cofactor-1) ∧
    T^[4174] (4*second cofactor-1)=T^[4175] (8*second cofactor-1) ∧
    T^[4173] (4*third cofactor-1)=T^[4174] (8*third cofactor-1) := by
  simp only [←run_eq]
  decide +kernel

/-- One genuine smaller exceptional link also suffices pointwise. -/
theorem one_child {P : ℕ→Prop} (inv : Invariant P) : G P root ↔ G P child := by
  have a : T^[732] (4*root-1)=T^[731] (4*child-1) := by simp only [←run_eq];decide +kernel
  have b : T^[42] (8*root-1)=T^[41] (8*child-1) := by simp only [←run_eq];decide +kernel
  exact imp_congr (of_meet inv ⟨_,_,a⟩) (of_meet inv ⟨_,_,b⟩)

#print axioms firsts
#print axioms strict
#print axioms free_helpers
#print axioms one_child
end CollatzConjecture.OriginalFourLinkWitness
