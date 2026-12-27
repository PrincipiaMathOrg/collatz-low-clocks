import Collatz.Community.Ledger.Row314SparseRay29Kraft

namespace CollatzConjecture.Row314PhysicalJacobiPayment

open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (V)
open Row314SparseRay29Kraft (buyer)

/-- The positive sign of the integer Eisenstein coefficient after its
positive divisor-sum factor has been removed, at a positive offset. -/
def Positive (a b v w : ℕ) : Prop :=
  27 * (8 ^ a * 27 ^ w) + 8 * (8 ^ v * 27 ^ b) < 216 * (8 ^ v * 27 ^ w) + 1

theorem positive_iff (a b v w : ℕ) : Positive a b v w ↔ a ≤ v ∧ b ≤ w := by
  unfold Positive
  constructor
  · intro h
    constructor
    · by_contra bad
      have ha : v + 1 ≤ a := by omega
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 8) ha
      have scaled := Nat.mul_le_mul_right (27 ^ w) hpow
      have reg : 8 * (8 ^ v * 27 ^ w) ≤ 8 ^ a * 27 ^ w := by
        simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using scaled
      have pos : 0 < 8 ^ v * 27 ^ b := by positivity
      omega
    · by_contra bad
      have hb : w + 1 ≤ b := by omega
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 27) hb
      have scaled := Nat.mul_le_mul_left (8 ^ v) hpow
      have reg : 27 * (8 ^ v * 27 ^ w) ≤ 8 ^ v * 27 ^ b := by
        simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using scaled
      have pos : 0 < 8 ^ a * 27 ^ w := by positivity
      omega
  · rintro ⟨ha, hb⟩
    have x := Nat.mul_le_mul_right (27 ^ w) (Nat.pow_le_pow_right (by decide : 0 < 8) ha)
    have y := Nat.mul_le_mul_left (8 ^ v) (Nat.pow_le_pow_right (by decide : 0 < 27) hb)
    omega

set_option exponentiation.threshold 1024 in
private theorem stride (j : ℕ) : buyer j = buyer 0 + (2 ^ 11 * 3 ^ 907) * j := by
  unfold Row314SparseRay29Kraft.buyer Row314SparseRay29Kraft.oldIndex
  unfold Row314SparseKraftDual700.buyer
  ring

private theorem regroup (x a y b m : ℕ) : x * a * (y * b) * m = x * y * (a * b * m) := by
  ac_rfl

/-- The data for a positive offset can be any factorization. Coprimality
of the last factor is needed only to identify the *exact* coefficient. -/
theorem chart (v w m : ℕ) (h : Positive 11 907 v w) :
    ∃ j, buyer 0 + 2 ^ v * 3 ^ w * m = buyer j := by
  obtain ⟨hv, hw⟩ := (positive_iff 11 907 v w).mp h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hw
  refine ⟨2 ^ k * 3 ^ l * m, ?_⟩
  rw [stride (2 ^ k * 3 ^ l * m), hk, hl, pow_add, pow_add]
  exact congrArg (fun n : ℕ => buyer 0 + n) (regroup (2^11) (2^k) (3^907) (3^l) m)

theorem from_sparse {P : ℕ → Prop} (inv : Inv P) (c v w m : ℕ)
    (addr : c = buyer 0 ∨ (c = buyer 0 + 2 ^ v * 3 ^ w * m ∧ Positive 11 907 v w))
    (below : Below V P c) : Q P c := by
  obtain ⟨j, rfl⟩ : ∃ j, c = buyer j := by
    rcases addr with base | ⟨hc, test⟩
    · exact ⟨0, base⟩
    · obtain ⟨j, hj⟩ := chart v w m test
      exact ⟨j, hc.trans hj⟩
  exact Row314SparseRay29Kraft.from_sparse inv j below

theorem from_height_one {P : ℕ → Prop} (inv : Inv P) (c v w m h : ℕ)
    (addr : c = buyer 0 ∨ (c = buyer 0 + 2 ^ v * 3 ^ w * m ∧ Positive 11 907 v w))
    (near : c ≤ 1769481 * (82 + 576 * h)) (below : Below old P (82 + 576 * h)) : Q P c := by
  obtain ⟨j, rfl⟩ : ∃ j, c = buyer j := by
    rcases addr with base | ⟨hc, test⟩
    · exact ⟨0, base⟩
    · obtain ⟨j, hj⟩ := chart v w m test
      exact ⟨j, hc.trans hj⟩
  exact Row314SparseRay29Kraft.from_height_one inv h j near below

end CollatzConjecture.Row314PhysicalJacobiPayment
