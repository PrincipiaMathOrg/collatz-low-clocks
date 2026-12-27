import Collatz.Community.Ledger.HeightOneDensePhysicalBallot
import Collatz.Community.Ledger.HeightOnePermanentOriginalBuyers

namespace CollatzConjecture.HeightOneDenseOriginalBuyers

open HeightOneDyadicRefinements HeightOneDensePhysicalBallot
open Row314CriticalTransfer (Valid Inv)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)

/-- Both original comparison rules at the same positive buyer. -/
def Paid (z : ℕ) : Prop :=
  (∀ P : ℕ → Prop, Inv P → Valid (1+z) → Below old P (1+z) → ThreeLowPairRank.Q P (1+z)) ∧
  (∀ P : ℕ → Prop, Inv P → TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (1+z) →
    TriplingOneFamilySparseRequests.Q P (1+z))

private theorem rails (budget : DepthBudget) (F : ℕ) (fp : 0 < F) (cap : F ≤ 2^2131) :
    DenseBuy (fun z => ¬ HeightOnePermanentBallot.surviving F (1+z)) := by
  have cap9 := Nat.mul_le_mul_left 9 cap
  have cap1 : F ≤ 9*2^2131 :=
    cap.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 9))
  have lo := dense_escape budget 1 1 F (by decide) fp cap1
  have hi := dense_escape budget 8 9 (9*F) (by decide) (Nat.mul_pos (by decide) fp) cap9
  have both := inter lo hi
  intro a d
  obtain ⟨r,e,ok⟩ := both a d
  refine ⟨r,e,?_⟩
  intro j
  let z := a+2^d*(r+2^e*j)
  obtain ⟨⟨m,hl⟩,⟨n,hu⟩⟩ := ok j
  have low : FullHorizonOccupancy.prefixPass (HeightOneWalletBallot.gate F) m (1+z) = false := by
    change FullHorizonOccupancy.prefixPass (HeightOnePrefixCount.g F) m (1+1*z) = false at hl
    rw [Nat.one_mul] at hl
    change FullHorizonOccupancy.prefixPass (HeightOnePrefixCount.g F) m (1+z) = false
    exact hl
  have up : FullHorizonOccupancy.prefixPass (HeightOneWalletBallot.gate (9*F)) n (9*(1+z)-1) = false := by
    have addr : 9*(1+z)-1 = 8+9*z := by omega
    rw [addr]
    exact hu
  rintro (permanent | permanent)
  · exact Bool.false_ne_true (low.symm.trans (permanent m))
  · exact Bool.false_ne_true (up.symm.trans (permanent n))

theorem dense (budget : DepthBudget) : DenseBuy Paid := by
  have three := rails budget (2^2131) (Nat.pow_pos (by decide)) (le_refl _)
  have sparse := rails budget 196609 (by decide) (by decide +kernel)
  intro a d
  obtain ⟨r,e,ok⟩ := inter three sparse a d
  refine ⟨r,e,?_⟩
  intro j
  exact ⟨fun _ inv valid prior =>
    HeightOnePermanentOriginalBuyers.three_original inv valid prior (ok j).1,
    fun _ inv prior =>
    HeightOnePermanentOriginalBuyers.sparse_original inv (by omega) prior (ok j).2⟩

theorem original_pair (all : ∀ z, Paid z) :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 := by
  constructor
  · intro h _ _ _ _ below
    let b := Row314CommonRank.parent h
    have valid : Valid b := by change 0 < 82+288*h ∧ (82+288*h)%9=1; constructor <;> omega
    have he : 1+(b-1)=b := by have := valid.1; omega
    have pair := (all (b-1)).1 ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    rw [he] at pair
    exact pair valid below
  · intro P inv b pos _ _ below
    have he : 1+(b-1)=b := by omega
    have pair := (all (b-1)).2 P inv
    rw [he] at pair
    exact pair below

theorem both_of_failure_progression (budget : DepthBudget)
    (persist : ∀ z, ¬ Paid z → ∃ a d : ℕ, ∀ k : ℕ, ¬ Paid (a+2^d*k)) :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  original_pair (all_of_failure_progression (dense budget) persist)

#print axioms dense
#print axioms original_pair
#print axioms both_of_failure_progression
end CollatzConjecture.HeightOneDenseOriginalBuyers
