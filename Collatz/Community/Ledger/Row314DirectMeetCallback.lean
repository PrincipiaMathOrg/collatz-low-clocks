import Collatz.Community.Ledger.Row314CrossedCallbackReduction
import Collatz.Community.Ledger.Original54Cell33Phase

namespace CollatzConjecture.Row314DirectMeetCallback

open ThreeLowPairRank (Q)
open Row314CrossedCallbackReduction (SparseCallback SparseCallbackNotSwapped)
open Row314SmallerTransfers (Meets)
open private meet_labels from Collatz.Community.Ledger.Row314SmallerTransfers

/-- The two arms meet, allowing the clocks to differ. -/
def Direct (h : ℕ) : Prop :=
  Meets (82+288*h) (9*(82+288*h)-1)

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (hit : Direct h) : Q P (82+288*h) :=
  meet_labels inv hit

/-- Add a direct meet to the checked cases while keeping the weight and all other guards. -/
theorem sparse_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop) :
    SparseCallback W S K Six Checked P ↔
      SparseCallback W S K Six (fun h => Checked h ∨ Direct h) P := by
  constructor
  · intro original h mask nspec nsix npaid nchecked below
    exact original h mask nspec nsix npaid (fun hit => nchecked (Or.inl hit)) below
  · intro reduced h mask nspec nsix npaid nchecked below
    by_cases hit : Direct h
    · exact pay inv hit
    · exact reduced h mask nspec nsix npaid (fun h => h.elim nchecked hit) below

/-- The direct-meet and crossed-donor guards can be added at the same weight. -/
theorem sparse_iff_not_swapped {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop) :
    SparseCallback W S K Six Checked P ↔
      SparseCallbackNotSwapped W S K Six (fun h => Checked h ∨ Direct h) P :=
  (sparse_iff inv W S K Six Checked).trans
    (Row314CrossedCallbackReduction.sparse_iff_not_swapped inv W S K Six _)

/-- An arbitrary guarded callback can omit the direct-meet cases. -/
theorem guarded_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (G : ℕ → Prop) :
    (∀ h, G h → TriplingAgreementBelowWith W P (82+288*h) → Q P (82+288*h)) ↔
      (∀ h, G h → ¬Direct h → TriplingAgreementBelowWith W P (82+288*h) → Q P (82+288*h)) := by
  constructor
  · intro original h guard _ below
    exact original h guard below
  · intro reduced h guard below
    by_cases hit : Direct h
    · exact pay inv hit
    · exact reduced h guard hit below

theorem phase_direct : Direct 43302597053960943 := by
  unfold Direct
  rw [show 82+288*43302597053960943 = Original54Crossed.B 33 39383 by
    rw [Original54Cell33Phase.b_eq]]
  exact Original54Cell33Phase.meets

theorem phase_not_merged :
    ¬OriginalPaidRayResidual.Merged (82+288*43302597053960943) := by
  rw [show 82+288*43302597053960943 = Original54Crossed.B 33 39383 by
    rw [Original54Cell33Phase.b_eq]]
  exact Original54Cell33Phase.not_merged

#print axioms sparse_iff_not_swapped
#print axioms phase_direct
end CollatzConjecture.Row314DirectMeetCallback
