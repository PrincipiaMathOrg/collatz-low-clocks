import Mathlib
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.MixedResiduesMore

/-!
# Residual cells of profile (2;1,4): the forced tower from 9 B - 1

Parents B = 10 + 144 k with 243 k + 17 = 2^h w, 3 ≤ h (any w).
* `child_two`, `top_eq`, `climb`, `child_orbit` (T): T^2 (9 B - 1) = 972 k + 67
  = 2^(h+2) w - 1 and T^(i+2) (9 B - 1) = 3^i 2^(h+2-i) w - 1 for i ≤ h + 2;
* `node_not_gate` (G): none of these nodes is 10 mod 144 or 89 mod 1296;
* `forward_clear`: for every j ≤ h + 4 the node T^j (9 B - 1) is not 10 mod 144,
  is larger than B, and for 0 < j is not 89 mod 1296;
* `top_preimage`, `back_one`, `back_two`, `back_three` (D): the only preimage of
  972 k + 67 is its double; T (6 B - 1) = 9 B - 1, T (4 B - 1) = 6 B - 1, 3 ∣ 4 B - 1.
So on these cells the first h + 4 forward steps from the child meet no family
gate and no smaller form. No comparison is proved here.
-/
namespace CollatzConjecture.TriplingProfile214TowerExclusion
open Function

theorem step_even (t : ℕ) : shortcutStep^[1] (2 * t) = t := by
  rw [show 2 * t = 0 + 2 ^ 1 * t by ring, shortcutIterate_add_pow,
    show shortcutStep^[1] 0 = 0 by first | decide | rfl,
    show shortcutSlope 1 0 = 1 by first | decide | rfl]
  ring

theorem step_odd (t : ℕ) : shortcutStep^[1] (2 * t + 1) = 3 * t + 2 := by
  rw [show 2 * t + 1 = 1 + 2 ^ 1 * t by ring, shortcutIterate_add_pow,
    show shortcutStep^[1] 1 = 2 by first | decide | rfl,
    show shortcutSlope 1 1 = 3 by first | decide | rfl]
  ring

theorem child_one (k : ℕ) : shortcutStep^[1] (89 + 1296 * k) = 134 + 1944 * k := by
  rw [show 89 + 1296 * k = 2 * (44 + 648 * k) + 1 by ring, step_odd]
  ring

theorem child_two (k : ℕ) : shortcutStep^[2] (89 + 1296 * k) = 67 + 972 * k := by
  rw [show 89 + 1296 * k = 89 + 2 ^ 2 * (324 * k) by ring, shortcutIterate_add_pow,
    show shortcutStep^[2] 89 = 67 by first | decide | rfl,
    show shortcutSlope 2 89 = 3 by first | decide | rfl]
  ring

theorem top_eq (k h w : ℕ) (hX : 243 * k + 17 = 2 ^ h * w) :
    67 + 972 * k = 2 ^ (h + 2) * w - 1 := by
  have e : 2 ^ (h + 2) * w = 4 * (2 ^ h * w) := by rw [pow_add]; ring
  rw [e, ← hX]; omega

theorem climb (N w i : ℕ) (hw : 0 < w) (hi : i ≤ N) :
    shortcutStep^[i] (2 ^ N * w - 1) = 3 ^ i * 2 ^ (N - i) * w - 1 := by
  have e : 2 ^ N * w = 2 ^ i * (2 ^ (N - i) * w) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
  have e' : 3 ^ i * 2 ^ (N - i) * w = 3 ^ i * (2 ^ (N - i) * w) := by ring
  rw [e, e', adaptive_odd_shift i (2 ^ (N - i) * w) (by positivity)]

theorem child_orbit (k h w i : ℕ) (hX : 243 * k + 17 = 2 ^ h * w) (hw : 0 < w)
    (hi : i ≤ h + 2) :
    shortcutStep^[i + 2] (89 + 1296 * k) = 3 ^ i * 2 ^ (h + 2 - i) * w - 1 := by
  rw [iterate_add_apply, child_two, top_eq k h w hX, climb (h + 2) w i hw hi]

theorem node_not_gate (N w i : ℕ) (hN : 5 ≤ N) (hw : 0 < w) (hi : i ≤ N) :
    (3 ^ i * 2 ^ (N - i) * w - 1) % 144 ≠ 10 ∧
      (3 ^ i * 2 ^ (N - i) * w - 1) % 1296 ≠ 89 := by
  by_cases hj : i + 2 ≤ N
  · obtain ⟨j, hj'⟩ : ∃ j, N - i = j + 2 := ⟨N - i - 2, by omega⟩
    have hc : 3 ^ i * 2 ^ (N - i) * w = 4 * (3 ^ i * 2 ^ j * w) := by
      rw [hj', pow_add]; ring
    have hpos : 0 < 3 ^ i * 2 ^ j * w := by positivity
    rw [hc]
    generalize 3 ^ i * 2 ^ j * w = c at hpos
    constructor <;> omega
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 4 := ⟨i - 4, by omega⟩
    have hc : 3 ^ (m + 4) * 2 ^ (N - (m + 4)) * w = 81 * (3 ^ m * 2 ^ (N - (m + 4)) * w) := by
      rw [pow_add]; ring
    have hpos : 0 < 3 ^ m * 2 ^ (N - (m + 4)) * w := by positivity
    rw [hc]
    generalize 3 ^ m * 2 ^ (N - (m + 4)) * w = c at hpos
    constructor <;> omega

theorem node_large (k h w i : ℕ) (hX : 243 * k + 17 = 2 ^ h * w) (hi : i ≤ h + 2) :
    10 + 144 * k < 3 ^ i * 2 ^ (h + 2 - i) * w - 1 := by
  have e : 2 ^ (h + 2) * w = 2 ^ i * 2 ^ (h + 2 - i) * w := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  have hp : 2 ^ i ≤ 3 ^ i := Nat.pow_le_pow_left (by norm_num) i
  have hle : 2 ^ i * 2 ^ (h + 2 - i) * w ≤ 3 ^ i * 2 ^ (h + 2 - i) * w :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
  have ht := top_eq k h w hX
  rw [e] at ht
  generalize 2 ^ i * 2 ^ (h + 2 - i) * w = a at hle ht
  generalize 3 ^ i * 2 ^ (h + 2 - i) * w = b at hle ⊢
  omega

/-- The first h + 4 forward nodes from the child 9 B - 1 meet no family gate
and stay above the parent. -/
theorem forward_clear (k h w j : ℕ) (hX : 243 * k + 17 = 2 ^ h * w) (hh : 3 ≤ h)
    (hj : j ≤ h + 4) :
    shortcutStep^[j] (89 + 1296 * k) % 144 ≠ 10 ∧
      (0 < j → shortcutStep^[j] (89 + 1296 * k) % 1296 ≠ 89) ∧
      10 + 144 * k < shortcutStep^[j] (89 + 1296 * k) := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hX; omega
    · exact h0
  rcases j with _ | _ | i
  · simp only [iterate_zero, id_eq]
    exact ⟨by omega, fun h0 => absurd h0 (lt_irrefl 0), by omega⟩
  · rw [show (0 : ℕ) + 1 = 1 from rfl, child_one]
    exact ⟨by omega, fun _ => by omega, by omega⟩
  · have hi : i ≤ h + 2 := by omega
    rw [show i + 1 + 1 = i + 2 from rfl, child_orbit k h w i hX hw hi]
    have hg := node_not_gate (h + 2) w i (by omega) hw hi
    exact ⟨hg.1, fun _ => hg.2, node_large k h w i hX hi⟩

/-- The only shortcut preimage of 972 k + 67 is its double. -/
theorem top_preimage (k y : ℕ) (hy : shortcutStep^[1] y = 67 + 972 * k) :
    y = 2 * (67 + 972 * k) := by
  rcases Nat.even_or_odd' y with ⟨t, rfl | rfl⟩
  · rw [step_even] at hy; omega
  · rw [step_odd] at hy; omega

theorem back_one (k : ℕ) :
    shortcutStep^[1] (6 * (10 + 144 * k) - 1) = 9 * (10 + 144 * k) - 1 := by
  rw [show 6 * (10 + 144 * k) - 1 = 2 * (29 + 432 * k) + 1 by omega, step_odd]; omega

theorem back_two (k : ℕ) :
    shortcutStep^[1] (4 * (10 + 144 * k) - 1) = 6 * (10 + 144 * k) - 1 := by
  rw [show 4 * (10 + 144 * k) - 1 = 2 * (19 + 288 * k) + 1 by omega, step_odd]; omega

theorem back_three (k : ℕ) : 3 ∣ 4 * (10 + 144 * k) - 1 := ⟨13 + 192 * k, by omega⟩

end CollatzConjecture.TriplingProfile214TowerExclusion
