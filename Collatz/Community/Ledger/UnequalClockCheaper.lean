import Mathlib
import Collatz.Community.Ledger.UnequalClockRigidity

/-!
# Cheaper `9C - 1` starts cannot meet the upper arm (n-4ee0ace044 §3, remark)

If a grid start meeting the upper arm has `x + 1 = 2^a 3^b w` with `a + b ∈ {E-1, E}`
(`UnequalClockRigidity.rigidity`, `E = h+2`) and `w` odd, then `x = 9C - 1` with
`C = 10 + 144 l` forces `a = 1` (as `9C ≡ 2 mod 4`), hence `b ≥ h` and
`x + 1 ≥ 2·3^h w > 9·2^h w = 9v > 9B`: no cheaper `C` is reached this way.
-/

namespace CollatzConjecture.UnequalClockCheaper

theorem nine_two_lt (h : ℕ) (hh : 4 ≤ h) : 9 * 2 ^ h < 2 * 3 ^ h := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [pow_add, pow_add]
  have : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) e
  have : 0 < 2 ^ e := by positivity
  norm_num
  nlinarith

theorem cheaper_excluded {h w a b l : ℕ} (hh : 4 ≤ h) (hw : w % 2 = 1)
    (hx : 90 + 1296 * l = 2 ^ a * 3 ^ b * w) (hab : a + b + 1 = h + 2 ∨ a + b = h + 2) :
    9 * (2 ^ h * w) < 90 + 1296 * l := by
  have hodd : (3 ^ b * w) % 2 = 1 := by
    have h1 : Odd (3 ^ b) := Odd.pow (by decide)
    have h2 : Odd w := Nat.odd_iff.mpr hw
    exact Nat.odd_iff.mp (h1.mul h2)
  rcases Nat.lt_trichotomy a 1 with ha | ha | ha
  · have : a = 0 := by omega
    subst this
    rw [pow_zero, one_mul] at hx
    omega
  · subst ha
    have hb : h ≤ b := by omega
    have h3 : 3 ^ h ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have key := nine_two_lt h hh
    have hw0 : 0 < w := by omega
    rw [hx, pow_one]
    calc 9 * (2 ^ h * w) = (9 * 2 ^ h) * w := by ring
      _ < (2 * 3 ^ h) * w := Nat.mul_lt_mul_of_pos_right key hw0
      _ ≤ (2 * 3 ^ b) * w := by gcongr
      _ = 2 * 3 ^ b * w := by ring
  · exfalso
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
    have e : 2 ^ (c + 2) * 3 ^ b * w = 4 * (2 ^ c * 3 ^ b * w) := by rw [pow_add]; ring
    rw [e] at hx
    omega

end CollatzConjecture.UnequalClockCheaper
