import Mathlib

/-! Rows (2,1), (2,2), (2,4) buyer forms (lean-dd086911c7a6).

Exact buyer arithmetic for `B = 82 + 576u` on the three rows, the
common `82 mod 576` residue, and old-price strata interfaces
(marked `B`, unmarked Shield `K * 2^30 * B`, unmarked non-Shield
`K * 2^(96+32*grade) * B`).  Landed-definition identification and
RemainingOffRay payment remain unproved inputs. -/

namespace RowsBuyerForms

/-- Buyer form `B = 82 + 576u`. -/
def B (u : ℕ) : ℕ := 82 + 576 * u

theorem row21 (n : ℕ) : B (2 * n) = 82 + 1152 * n := by
  unfold B; ring

theorem row22 (n : ℕ) : B (1 + 4 * n) = 658 + 2304 * n := by
  unfold B; ring

theorem row24 (n : ℕ) : B (11 + 16 * n) = 6418 + 9216 * n := by
  unfold B; ring

theorem B_mod576 (u : ℕ) : B u % 576 = 82 := by
  unfold B
  rw [Nat.add_mul_mod_self_left]

theorem row21_mod576 (n : ℕ) : (82 + 1152 * n) % 576 = 82 := by
  rw [← row21 n]; exact B_mod576 _

theorem row22_mod576 (n : ℕ) : (658 + 2304 * n) % 576 = 82 := by
  rw [← row22 n]; exact B_mod576 _

theorem row24_mod576 (n : ℕ) : (6418 + 9216 * n) % 576 = 82 := by
  rw [← row24 n]; exact B_mod576 _

/-- Rows are nested progressions: (2,4) parameters land in the
    (2,2) parameter shape, which lands in the (2,1) shape up to
    the stated offsets. -/
theorem row24_param (n : ℕ) : 11 + 16 * n = 1 + 4 * (2 + 4 * n) + 2 := by
  ring

theorem B_pos (u : ℕ) : 0 < B u := by unfold B; omega

theorem B_strictMono : StrictMono B := by
  intro a b h
  unfold B
  omega

/-- Old-price strata, as interfaces over the rationals:
    marked price `B`, unmarked Shield price `K * 2^30 * B`,
    unmarked non-Shield price `K * 2^(96 + 32*grade) * B`. -/
def markedPrice (b : ℚ) : ℚ := b

def shieldPrice (K b : ℚ) : ℚ := K * 2 ^ 30 * b

def nonShieldPrice (K b : ℚ) (grade : ℕ) : ℚ :=
  K * 2 ^ (96 + 32 * grade) * b

theorem shieldPrice_eq (K b : ℚ) :
    shieldPrice K b = K * 1073741824 * b := by
  unfold shieldPrice; norm_num

/-- Strata ordering for nonnegative `K, b`: marked ≤ Shield
    whenever `1 ≤ K * 2^30`, and Shield ≤ non-Shield. -/
theorem marked_le_shield {K b : ℚ} (hb : 0 ≤ b)
    (hK : 1 ≤ K * 2 ^ 30) :
    markedPrice b ≤ shieldPrice K b := by
  unfold markedPrice shieldPrice
  calc b = 1 * b := by ring
    _ ≤ (K * 2 ^ 30) * b := by
        exact mul_le_mul_of_nonneg_right hK hb
    _ = K * 2 ^ 30 * b := by ring

theorem shield_le_nonShield {K b : ℚ} (hK : 0 ≤ K) (hb : 0 ≤ b)
    (grade : ℕ) :
    shieldPrice K b ≤ nonShieldPrice K b grade := by
  unfold shieldPrice nonShieldPrice
  have hpow : (2 : ℚ) ^ 30 ≤ 2 ^ (96 + 32 * grade) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  calc K * 2 ^ 30 * b = (K * b) * 2 ^ 30 := by ring
    _ ≤ (K * b) * 2 ^ (96 + 32 * grade) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hb)
    _ = K * 2 ^ (96 + 32 * grade) * b := by ring

theorem sanity : B 0 = 82 ∧ B 1 = 658 ∧ B 11 = 6418 := by
  norm_num [B]

end RowsBuyerForms
