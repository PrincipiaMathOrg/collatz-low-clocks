import Mathlib

/-! Abstract arithmetic: wplus(P) < 2^P for P ≥ 8, P=8 extremal evaluations.
No Step/S/Q(B) claim. -/

namespace WplusBound

theorem wplus_lt (P : ℕ) (hP : 8 ≤ P) :
    (19 * 2 ^ (P - 3) + 229) / 13 < 2 ^ P := by
  obtain ⟨k, rfl⟩ : ∃ k, P = k + 8 := ⟨P - 8, by omega⟩
  have h1 : 2 ^ (k + 8 - 3) = 32 * 2 ^ k := by
    rw [show k + 8 - 3 = k + 5 by omega, pow_add]; norm_num; ring
  have h2 : 2 ^ (k + 8) = 256 * 2 ^ k := by
    rw [pow_add]; norm_num; ring
  rw [h1, h2]
  apply Nat.div_lt_of_lt_mul
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  nlinarith [hk]

theorem eval8 : (19 * 2 ^ 5 + 229) / 13 = 64 ∧ (5 * 2 ^ 6 + 55) / 17 = 22 := by
  norm_num

end WplusBound
