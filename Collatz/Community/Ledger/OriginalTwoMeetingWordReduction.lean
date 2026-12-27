import Collatz.Community.Ledger.OriginalPaidGateTransport
import Collatz.Community.Ledger.OriginalMeetingWordAncestor

/-! # Independently prescribing the smaller original pair's first meeting

The lower-rank pair is chosen in the specified binary cylinder. Its
own first contact is preserved even when the clocks on its two tips
are chosen independently.
-/
namespace CollatzConjecture.OriginalTwoMeetingWordReduction

open Function Filter
open OriginalSinglePairReduction (upper)
open OriginalRelativeMeetingWindow (Exact)
open OriginalExactClockRealization (WordAt)
open OriginalPaidGateTransport (Enters Reduction)
open WidePaidDiophantine (CZRational23)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
local notation "T" => shortcutStep
set_option Elab.async false

def First (C l : ℕ) : Prop :=
  ∀ i j, i+j ≤ 2*l → (T^[i] C=T^[j] (upper C) ↔ i=l ∧ j=l)

/-- A child on the chart may be taken above any fixed bound, with its
original independent-clock minimum and its row-zero arithmetic profile. -/
theorem child {l : ℕ} (four : 4 ≤ l) (word : WordAt l) (L : ℕ) :
    ∃ d D M, Enters (fun C=>L < C ∧ C%144=10 ∧ First C l) d D M := by
  obtain ⟨b,bp,bs,digits,run⟩:=word
  obtain ⟨d,D,E,_,dp,_,all⟩:=OriginalMeetingWordAncestor.universal four bp bs digits
    (fun C near=>(run C near).meet)
  let bound:=max L (2*3^(2*l))
  refine ⟨d,D,E+bound,?_⟩
  intro y enough phase
  let C:=D*(y+1)-E
  obtain ⟨cp,profile,near,low,high⟩:=all y phase
  have mass : y+1 ≤ D*(y+1) := Nat.le_mul_of_pos_left _ dp
  have wide : bound < C := by dsimp only [C];omega
  exact ⟨C,cp,Nat.sub_le ..,⟨(le_max_left ..).trans_lt wide,profile,
    OriginalRelativeMeetingWindow.first ((le_max_right ..).trans_lt wide) (run C near)⟩,low,high⟩

theorem prescribed {l : ℕ} (cz : CZRational23) (four : 4 ≤ l) (word : WordAt l) (F H L : ℕ) :
    ∀ᶠ r in atTop, WordAt r → ∃ B C, S B ∧ Residual4 B ∧ Exact B r ∧
      (L < C ∧ C%144=10 ∧ First C l) ∧ Reduction F H r B C := by
  obtain ⟨d,D,M,site⟩:=child four word L
  exact OriginalPaidGateTransport.lift cz site F H

#print axioms child
#print axioms prescribed
end CollatzConjecture.OriginalTwoMeetingWordReduction
