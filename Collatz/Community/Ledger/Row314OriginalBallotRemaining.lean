import Collatz.Community.Ledger.HeightOneTwoPortBallot
import Collatz.Community.Ledger.Row314DyadicAnchor

namespace CollatzConjecture.Row314OriginalBallotRemaining
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Active Valid Inv)
open Row314CommonRank (Below Guard parent)
open ThreeLowPairRank (Q)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option exponentiation.threshold 4096

abbrev fee : ℕ := 2^2131

theorem original {P : ℕ → Prop} {b : ℕ} (inv : Inv P) (valid : Valid b)
    (below : Below old P b) (easy : ¬ HeightOneTwoPortBallot.Residual fee b) : Q P b := by
  classical
  by_contra bad
  have active : Active old b := ⟨valid,P,inv,below,bad⟩
  obtain ⟨_,cases⟩ := Row314CriticalOriginal.two_original active
  have affordable : b ≤ old b := by
    rcases cases with e|e
    · exact e.ge
    · rw [e]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right b Row314CriticalOriginal.lp
  apply bad
  exact HeightOneTwoPortBallot.original inv valid.1
    (fun x px fit => Row314DyadicAnchor.small inv below px (fit.trans affordable)) easy

/-- All original guarded callbacks with the tariff and excluded purchases used in Remaining. -/
theorem remaining_iff {P : ℕ → Prop} (inv : Inv P) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed old h →
        ¬Row314BatchSeedCriterion.Covered h → HeightOneTwoPortBallot.Residual fee (parent h) →
        Below old P (parent h) → Q P (parent h) := by
  constructor
  · intro all h g cb unpaid uncovered _ below
    exact all h g cb unpaid uncovered below
  intro all h g cb unpaid uncovered below
  by_cases hard : HeightOneTwoPortBallot.Residual fee (parent h)
  · exact all h g cb unpaid uncovered hard below
  · exact original inv (by constructor <;> simp only [parent] <;> omega) below hard

#print axioms original
#print axioms remaining_iff
end CollatzConjecture.Row314OriginalBallotRemaining
