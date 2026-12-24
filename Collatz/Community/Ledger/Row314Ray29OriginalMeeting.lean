import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314OwnOneTwinVariableClock

namespace CollatzConjecture.Row314Ray29OriginalMeeting
open Row314CriticalOriginal (old L)
open Row314Ray29Transfer (B)
open Row314CommonRank (Below parent)
open private actual bounds from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096

private theorem face_le (n : ℕ) : 82+576*n ≤ old (82+576*n) := by
  have addr : 82+576*n = parent (2*n) := by unfold parent; omega
  rw [addr]
  have live := Row314OwnOneTwinVariableClock.own1_live (h := 2*n) (by omega)
  change parent (2*n) ≤ Row314CrossedFloorBatchCriterion.weight (parent (2*n))
  rw [actual live]
  exact Nat.le_mul_of_pos_left _ (bounds _).1

/-- True ray-29 cost, with the minimum original raw-buyer tariff allowed. -/
theorem price (n m : ℕ) (room : 2^360*B m < 82+576*n) :
    old (B m) < old (82+576*n) := by
  have kcap : Row314CostedPointed.K≤2^330 := by decide +kernel
  have lcap : L ≤ 2^360 := (Nat.mul_le_mul_right (2^30) kcap).trans (by decide +kernel)
  rw [Row314UnitContacts.price29]
  exact (Nat.mul_le_mul_right (B m) lcap).trans_lt (room.trans_le (face_le n))

/-- An affordable ordinary contact on each of the original two rails. -/
theorem paid (n m h k : ℕ) (room : 2^360*B m < 82+576*n)
    (lo : shortcutStep^[h] (B m) = shortcutStep^[k] (82+576*n))
    (hi : shortcutStep^[h] (9*B m-1) = shortcutStep^[k] (9*(82+576*n)-1)) :
    Row314CommonRank.Paid old (2*n) := by
  have addr : parent (2*n) = 82+576*n := by unfold parent; omega
  unfold Row314CommonRank.Paid
  rw [addr]
  exact Or.inr (Or.inr (Or.inl ⟨B m,by unfold B; omega,by unfold B; omega,price n m room,
    ⟨k,h,lo.symm⟩,⟨k,h,hi.symm⟩⟩))

theorem original (n m h k : ℕ) (room : 2^360*B m < 82+576*n)
    (lo : shortcutStep^[h] (B m) = shortcutStep^[k] (82+576*n))
    (hi : shortcutStep^[h] (9*B m-1) = shortcutStep^[k] (9*(82+576*n)-1))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below old P (82+576*n)) : ThreeLowPairRank.Q P (82+576*n) := by
  have addr : parent (2*n) = 82+576*n := by unfold parent; omega
  rw [←addr] at prior ⊢
  exact Row314CommonRank.pay inv (paid n m h k room lo hi) prior

#print axioms price
#print axioms paid
#print axioms original
end CollatzConjecture.Row314Ray29OriginalMeeting
