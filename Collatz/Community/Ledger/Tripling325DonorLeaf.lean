import Collatz.Community.Ledger.TriplingClockTwo225PackedInterval
import Collatz.Community.Ledger.TriplingDyadic6847Receiver
import Collatz.Community.Ledger.TriplingClockTwoNine

/-! A one-branch diagnostic for the landed 225 certificate and a wider replacement
progression at the common 325 and five-row masks. The replacement is word 2943
in the 225 donor bank. The original interval and vocabulary are the authors'. -/
namespace CollatzConjecture.Tripling325DonorLeaf
open TriplingGatesKernel (NCover gSafe)
abbrev common := TriplingDyadic6847Receiver.marks
abbrev five := TriplingClockTwoNine.marks ++ [(288,244),(288,28),(288,82),(576,460)]
private noncomputable abbrev tree := TriplingClockTwo225PackedInterval.t1
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Inspect a single child at each join; early leaves impose no constraint. -/
private def pick (bl : List (ℕ × ℕ)) : List ℕ → NCover → ℕ → ℕ → Bool
  | [], t, a, s => gSafe bl 38 38 t a s
  | i::p, .two l r, a, s =>
    if i = 0 then pick bl p l a (2*s) else pick bl p r (a+s) (2*s)
  | i::p, .three l m r, a, s =>
    if i = 0 then pick bl p l a (3*s) else if i = 1 then pick bl p m (a+s) (3*s)
    else pick bl p r (a+2*s) (3*s)
  | _::_, .word _, _, _ => true
  | _::_, .fork _ _ _, _, _ => true

private theorem pick_sound (bl : List (ℕ × ℕ)) (p : List ℕ) (t : NCover) (a s : ℕ)
    (h : gSafe bl 38 38 t a s = true) : pick bl p t a s = true := by
  induction p generalizing t a s with
  | nil => exact h
  | cons i p ih =>
    cases t with
    | word w => rfl
    | fork pre l r => rfl
    | two l r =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      simp only [pick]
      split
      · exact ih _ _ _ hl
      · exact ih _ _ _ hr
    | three l m r =>
      obtain ⟨hlm,hr⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hl,hm⟩ := Bool.and_eq_true_iff.mp hlm
      simp only [pick]
      split
      · exact ih _ _ _ hl
      · split
        · exact ih _ _ _ hm
        · exact ih _ _ _ hr

private def branch : List ℕ := [1,0,1,1,0,2,0,0,0,1,0,0]

private theorem failing_branch : pick common branch tree 2 1 = false := by decide +kernel

/-- The unmodified original donor tree fails at the 325 rank. -/
theorem donor_fails : TriplingChargedClassRank.gSafe common 38 38
    (TriplingGatesKernelBridge.toCanonical tree) 2 1 = false := by
  rw [TriplingGatesKernelBridge.canonical_eq]
  cases h : gSafe common 38 38 tree 2 1 with
  | false => rfl
  | true =>
    have hp := pick_sound common branch tree 2 1 h
    rw [failing_branch] at hp
    contradiction

def repair : List ℕ := [2,0,0,3,0,3,3,0,4,2,1,1,1,2,1,1,1,1,3]

theorem original_leaf :
    TriplingChargedClassRank.gSafe TriplingClockTwo225Retained.marks 38 38
      (.word [2,2,5]) 1839 20736 = true ∧
    TriplingChargedClassRank.gSafe common 38 38 (.word [2,2,5]) 1839 20736 = false := by
  decide +kernel

/-- The replacement covers every 543+648k, including every 1839+20736k. -/
theorem repair_checked :
    TriplingChargedClassRank.gSafe common 38 38 (.word repair) 543 648 = true ∧
    TriplingChargedClassRank.gSafe five 38 38 (.word repair) 543 648 = true ∧
    TriplingChargedClassRank.gSafe common 38 38 (.word repair) 1839 20736 = true ∧
    TriplingChargedClassRank.gSafe five 38 38 (.word repair) 1839 20736 = true := by
  decide +kernel

/-- Pricing the lost inverse gate at 152 times its physical value overshoots
the original leaf's 38-wallet by exactly 38 for every index. -/
theorem exact_gap (k : ℕ) :
    152*(460+5184*k) = 38*(1839+20736*k)+38 := by ring

#print axioms donor_fails
#print axioms original_leaf
#print axioms repair_checked
#print axioms exact_gap
end CollatzConjecture.Tripling325DonorLeaf
