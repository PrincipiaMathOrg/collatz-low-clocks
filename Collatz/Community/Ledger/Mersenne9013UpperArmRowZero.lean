import Collatz.Community.Ledger.Mersenne9013SourceDrops
import Collatz.Community.Ledger.Mersenne9013UpperArm

/-!
# Row 9013, upper arm: the helper parent c always drops at step 16

If 3^11 c + 7176802 = 2^22 X then c = 10362 mod 16384, so n = 4 c - 1 is
41447 mod 2^16 and its first strict positive drop is exactly step 16
(`first_drop`). Hence `drops n (Nat.size n) n = true` once 2^16 ≤ n (`row_zero_drop`),
and this holds for the helper c of `Mersenne9013UpperArm.uniform_gate`
(`upper_arm_row_zero`). So source row zero never funds c on the upper arm.
-/
namespace CollatzConjecture.Mersenne9013UpperArmRowZero
open TriplingMersenneSupport TriplingOneFamilySparseRequests Function

theorem residue (X c : ℕ) (eq : 177147 * c + 7176802 = 4194304 * X) :
    c % 16384 = 10362 ∧ (4 * c - 1) % 65536 = 41447 := by
  constructor <;> omega

theorem first_drop (X c : ℕ) (eq : 177147 * c + 7176802 = 4194304 * X) :
    (∀ i < 16, 4 * c - 1 ≤ shortcutStep^[i] (4 * c - 1)) ∧
      0 < shortcutStep^[16] (4 * c - 1) ∧ shortcutStep^[16] (4 * c - 1) < 4 * c - 1 :=
  Mersenne9013Sources.first_at 16 41447 (4 * c - 1)
    (show (4 * c - 1) % 65536 = 41447 from (residue X c eq).2)
    (by decide +kernel) (by decide +kernel)

theorem row_zero_drop (X c : ℕ) (eq : 177147 * c + 7176802 = 4194304 * X)
    (size : 2 ^ 16 ≤ 4 * c - 1) :
    drops (4 * c - 1) (Nat.size (4 * c - 1)) (4 * c - 1) = true :=
  Mersenne9013Sources.yields_drop (4 * c - 1) 16 size (first_drop X c eq).2

theorem upper_arm_row_zero (J c : ℕ) (large : 100 ≤ J)
    (tern : Nat.ModEq (3 ^ 14) (2 ^ (J + 1)) 3378688)
    (hc : c = ((2 ^ 22 * 2 ^ (J + 1) - 7196485) / 3 ^ 9 + 1) / 9) :
    177147 * c + 7176802 = 4194304 * 2 ^ (J + 1) ∧
      drops (4 * c - 1) (Nat.size (4 * c - 1)) (4 * c - 1) = true := by
  have hX : 2 ^ 20 ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨⟨y, hy0⟩, hy, -⟩ := Mersenne9013UpperArm.uniform_gate J large tern
  have hy0' : 4194304 * 2 ^ (J + 1) - 7196485 = 19683 * y := hy0
  have hy' : (4194304 * 2 ^ (J + 1) - 7196485) / 19683 =
      9 * (((4194304 * 2 ^ (J + 1) - 7196485) / 19683 + 1) / 9) - 1 := hy
  have hc' : c = ((4194304 * 2 ^ (J + 1) - 7196485) / 19683 + 1) / 9 := hc
  have hX' : 1048576 ≤ 2 ^ (J + 1) := hX
  generalize 2 ^ (J + 1) = X at hy0' hy' hc' hX' ⊢
  have eq : 177147 * c + 7176802 = 4194304 * X := by omega
  exact ⟨eq, row_zero_drop X c eq (show 65536 ≤ 4 * c - 1 by omega)⟩

end CollatzConjecture.Mersenne9013UpperArmRowZero
