import Collatz.Community.Ledger.OriginalH1BoundaryPrice
import Collatz.Community.Ledger.HOneBoundaryGraphJoin
import Collatz.Community.Ledger.RayFortyClass1841
namespace CollatzConjecture.HOneBoundaryPayment
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open HOneBoundaryLabelGraph (B)
open HOneBoundaryGraphBook (Valid)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/- Definitionally FifthBatchPhysical.cost. Keep the common dependency
independent of either path for Row314BatchShieldGeometry. -/
noncomputable abbrev cost (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra
open RayFortyClass1841 (stock)
abbrev Mark (extra : ℕ → Prop) := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
theorem buyer (extra : ℕ → Prop) (z : ℕ) : cost extra (B z)=Row314CostedPointed.K*(2^30*B z) := by
  have proof:=OriginalH1BoundaryPrice.price extra z
  rw [OriginalH1BoundaryWitness.physical] at proof
  exact proof

theorem wallet (extra : ℕ → Prop) {z c : ℕ} (valid : Valid z c) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (B z) := by
  classical
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  have buy (fit : stock c<2^30*B z) (physical : c<2^30*B z) :
      cost extra c<cost extra (B z) := by
    rw [buyer]
    by_cases hit : Mark extra c
    · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount hit]
      exact physical.trans_le (Nat.le_mul_of_pos_left _ k)
    rw [show cost extra c=Row314CostedPointed.K*stock c from Row314CostlyTerminalLift.at_retained hit]
    exact Nat.mul_lt_mul_of_pos_left fit k
  rcases valid with ⟨fl,five,nr,lt⟩|⟨sh,one,lt⟩
  · exact ⟨by omega,by omega,buy (by rw [RayFortyClass1841.floor_stock five nr fl];exact lt) lt⟩
  · have sc : stock c=2^30*c := shield_stock one sh
    exact ⟨by omega,by omega,buy
      (by rw [sc];exact Nat.mul_lt_mul_of_pos_left lt (by decide))
      (lt.trans_le (Nat.le_mul_of_pos_left _ (by decide)))⟩

theorem all_extra {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ) (below : Below (cost extra) P (B z)) : Q P (B z) := by
  apply HOneBoundaryGraphBook.all_z inv
  intro c valid
  obtain ⟨pos,one,lt⟩:=wallet extra valid
  exact below c pos one lt

theorem original_rank {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) (below : Below Row314CrossedFloorBatchCriterion.weight P (B z)) : Q P (B z) :=
  all_extra inv Extra z below

theorem support (z : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (B z) → Q P (B z) :=
  fun _ inv => original_rank inv z

#print axioms support
#print axioms original_rank
#print axioms wallet
end CollatzConjecture.HOneBoundaryPayment
