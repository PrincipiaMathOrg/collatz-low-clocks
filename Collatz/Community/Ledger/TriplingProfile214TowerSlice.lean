import Mathlib
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.TrivialCycleLadder

/-!
# Tower slice of profile (2;1,4): both exits, uniform in the height

Parents B = 10 + 144 k with 243 k + 17 = 2^(3+2n+e) w (any n, e, w).
* `parent_exit`: T^[7+2n] (10+144k) = 1 + 3^n 2^e w,
* `child_exit`: T^[7+2n+e] (9 B - 1) = 3^(5+2n+e) w - 1,
* `comparison_iff`: for every shortcut-invariant P the callback at B is the
  comparison P (1 + 3^n 2^e w) ↔ P (3^(5+2n+e) w - 1),
* `mersenne_slice`: for e = 0, w = 1, n = 15 + 81 t the parent is
  (2^(37+162t) - 2)/27 and the comparison is
  P (1 + 3^(15+81t)) ↔ P (3^(35+162t) - 1).
No comparison is proved here: the callback is restated at its two exits.
-/
namespace CollatzConjecture.TriplingProfile214TowerSlice
open Function

/-- Seven steps from a parent with k = 5 mod 8. -/
theorem parent_seven (j : ℕ) :
    shortcutStep^[7] (10 + 144 * (5 + 8 * j)) = 155 + 243 * j := by
  rw [show 10 + 144 * (5 + 8 * j) = 730 + 2 ^ 7 * (9 * j) by ring, shortcutIterate_add_pow,
    show shortcutStep^[7] 730 = 155 by first | decide | rfl,
    show shortcutSlope 7 730 = 27 by first | decide | rfl]
  ring

/-- Three steps from 9 B - 1. -/
theorem child_three (k : ℕ) : shortcutStep^[3] (89 + 1296 * k) = 101 + 1458 * k := by
  rw [show 89 + 1296 * k = 89 + 2 ^ 3 * (162 * k) by ring, shortcutIterate_add_pow,
    show shortcutStep^[3] 89 = 101 by first | decide | rfl,
    show shortcutSlope 3 89 = 9 by first | decide | rfl]
  ring

/-- The parent reaches 1 + 3^n 2^e w after 7 + 2n steps. -/
theorem parent_exit (n e w k : ℕ) (h : 243 * k + 17 = 2 ^ (3 + 2 * n + e) * w) :
    shortcutStep^[7 + 2 * n] (10 + 144 * k) = 1 + 3 ^ n * 2 ^ e * w := by
  have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [h22, ← pow_mul]
  have h8 : 2 ^ (3 + 2 * n + e) * w = 8 * (4 ^ n * (2 ^ e * w)) := by
    rw [h4]; ring
  have hm : 243 * k + 17 = 8 * (4 ^ n * (2 ^ e * w)) := h.trans h8
  generalize hmd : 4 ^ n * (2 ^ e * w) = m at hm
  obtain ⟨j, rfl⟩ : ∃ j, k = 5 + 8 * j := ⟨k / 8, by omega⟩
  have hmj : 155 + 243 * j = 1 + 4 ^ n * (2 ^ e * w) := by
    rw [hmd]; omega
  rw [show 7 + 2 * n = 2 * n + 7 by ring, iterate_add_apply, parent_seven, hmj,
    TrivialCycleLadder.ladder]
  ring

/-- The child 9 B - 1 reaches 3^(5+2n+e) w - 1 after 7 + 2n + e steps. -/
theorem child_exit (n e w k : ℕ) (h : 243 * k + 17 = 2 ^ (3 + 2 * n + e) * w) :
    shortcutStep^[7 + 2 * n + e] (89 + 1296 * k) = 3 ^ (5 + 2 * n + e) * w - 1 := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  have h6 : 2 ^ (4 + 2 * n + e) * (3 * w) = 6 * (2 ^ (3 + 2 * n + e) * w) := by
    rw [show 4 + 2 * n + e = (3 + 2 * n + e) + 1 by ring, pow_succ]; ring
  have hk : 101 + 1458 * k = 2 ^ (4 + 2 * n + e) * (3 * w) - 1 := by
    rw [h6, ← h]; omega
  have h3 : 3 ^ (5 + 2 * n + e) * w = 3 ^ (4 + 2 * n + e) * (3 * w) := by
    rw [show 5 + 2 * n + e = (4 + 2 * n + e) + 1 by ring, pow_succ]; ring
  rw [show 7 + 2 * n + e = (4 + 2 * n + e) + 3 by ring, iterate_add_apply, child_three, hk,
    adaptive_odd_shift (4 + 2 * n + e) (3 * w) (by omega), h3]

/-- The callback of the tower slice is the comparison of its two exits. -/
theorem comparison_iff {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (n e w k : ℕ)
    (h : 243 * k + 17 = 2 ^ (3 + 2 * n + e) * w) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (1 + 3 ^ n * 2 ^ e * w) ↔ P (3 ^ (5 + 2 * n + e) * w - 1)) := by
  have h1 : P (10 + 144 * k) ↔ P (1 + 3 ^ n * 2 ^ e * w) := by
    rw [← parent_exit n e w k h]; exact TrivialCycleLadder.label_iterate hp _ _
  have h2 : P (9 * (10 + 144 * k) - 1) ↔ P (3 ^ (5 + 2 * n + e) * w - 1) := by
    rw [show 9 * (10 + 144 * k) - 1 = 89 + 1296 * k by omega, ← child_exit n e w k h]
    exact TrivialCycleLadder.label_iterate hp _ _
  rw [h1, h2]

/-- The slice e = 0, w = 1, n = 15 + 81 t: parents (2^(37+162t) - 2)/27. -/
theorem mersenne_slice {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (t k : ℕ)
    (h : 243 * k + 17 = 2 ^ (33 + 162 * t)) :
    27 * (10 + 144 * k) + 2 = 2 ^ (37 + 162 * t) ∧
    ((P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P (1 + 3 ^ (15 + 81 * t)) ↔ P (3 ^ (35 + 162 * t) - 1))) := by
  refine ⟨?_, ?_⟩
  · have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [show 37 + 162 * t = (33 + 162 * t) + 4 by ring, pow_add, ← h, h16]; omega
  · have h' : 243 * k + 17 = 2 ^ (3 + 2 * (15 + 81 * t) + 0) * 1 := by
      rw [h]; ring
    have key := comparison_iff hp (15 + 81 * t) 0 1 k h'
    have e1 : 1 + 3 ^ (15 + 81 * t) * 2 ^ 0 * 1 = 1 + 3 ^ (15 + 81 * t) := by ring
    have e2 : 3 ^ (5 + 2 * (15 + 81 * t) + 0) * 1 = 3 ^ (35 + 162 * t) := by ring
    rw [e1, e2] at key
    exact key

end CollatzConjecture.TriplingProfile214TowerSlice
