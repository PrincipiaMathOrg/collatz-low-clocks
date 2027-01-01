import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.BoundedEvenRunsPayment

/-!
# Rows 0 and 12172 fall on the bounded-even-run family (n-0aa4d8554e, literal membership)

On the deep tower `v = 2 ^ h w = 17 + 243 k`, `B = 10 + 144 k`, the three-row reduction
n-68fcdc70c5 has sources `N₀ = 4 B - 1`, `N₁ = 2 v - 1` and `N₂ = v / 4 - 1`. This file proves the
first two fall on every member of the bounded-even-run family of n-0aa4d8554e:

* `row0_walk`: `T^(h+6) (4 B - 1) = X = 3 ^ (h+2) w - 1` (parity word `1110 1^(h+2)`);
* `row1_walk`: `T^(h+1) (2 v - 1) = Y = 3 ^ (h+1) w - 1`;
* `merge`: if `4 ∣ X` and `X = 3 Y + 2` then `T^2 Y = T^2 X`;
* `falls`: under the family hypotheses of `BoundedEvenRunsPayment.payment`, with `c = n - 6`,
  both sources drop strictly below their start at clocks `h + 6 + c` and `h + 1 + c`, and each
  start is at least `2 ^ (clock - 1)` (the horizon convention of the literal replay).

The drop uses the payment bound `196609 T^n X ≤ B` and two one-odd triples before `n`
(`3 y < 8 T³ y`), so `T^c X < 64 B / (9 * 196609)`. Survival of `N₂` is
`BoundedEvenRunsSurvival.survives`.
-/

namespace CollatzConjecture.BoundedEvenRunsFalls

open Function BoundedEvenRunsPayment

/-- Row 0 reaches the tower exit `X` at clock `h + 6`. -/
theorem row0_walk {h w k : ℕ} (hv : 2 ^ h * w = 17 + 243 * k) :
    shortcutStep^[h + 6] (4 * (10 + 144 * k) - 1) = 3 ^ (h + 2) * w - 1 := by
  have e0 : 4 * (10 + 144 * k) - 1 = 2 ^ 3 * (5 + 72 * k) - 1 := by norm_num; omega
  have e1 : shortcutStep^[3] (2 ^ 3 * (5 + 72 * k) - 1) = 2 * (2 ^ (h + 2) * w - 1) := by
    rw [shortcutIterate_two_pow_mul_sub_one, pow_add]
    have : 2 ^ h * 2 ^ 2 * w = 4 * (17 + 243 * k) := by rw [← hv]; ring
    rw [this]; norm_num; omega
  rw [e0, show h + 6 = (h + 2) + 4 by ring, iterate_add_apply shortcutStep (h + 2) 4,
    show (4 : ℕ) = 1 + 3 by rfl, iterate_add_apply shortcutStep 1 3, e1,
    iterate_one, shortcutStep_two_mul, shortcutIterate_two_pow_mul_sub_one]

/-- Row 12172 reaches `Y = 3 ^ (h+1) w - 1` at clock `h + 1`. -/
theorem row1_walk (h w : ℕ) :
    shortcutStep^[h + 1] (2 ^ (h + 1) * w - 1) = 3 ^ (h + 1) * w - 1 :=
  shortcutIterate_two_pow_mul_sub_one _ _

/-- Two synchronous steps merge `Y` with `X = 3 Y + 2` when `4 ∣ X`. -/
theorem merge {X Y : ℕ} (hXY : X = 3 * Y + 2) (h4 : X % 4 = 0) :
    shortcutStep^[2] Y = shortcutStep^[2] X := by
  obtain ⟨c, rfl⟩ : ∃ c, X = 4 * c := ⟨X / 4, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, Y = 2 * d := ⟨Y / 2, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, d = 2 * e + 1 := ⟨d / 2, by omega⟩
  have hc : c = 3 * e + 2 := by omega
  subst he hc
  simp only [iterate_succ_apply, iterate_zero_apply, shortcutStep_two_mul,
    shortcutStep_two_mul_add_one]
  rw [show 4 * (3 * e + 2) = 2 * (2 * (3 * e + 2)) by ring, shortcutStep_two_mul,
    shortcutStep_two_mul]

/-- A one-odd triple at least multiplies by `3 / 8`: `3 y < 8 T³ y`. -/
theorem triple_lt {y : ℕ} (h : OneOddTriple y) : 3 * y < 8 * shortcutStep^[3] y := by
  rcases h with h | h | h <;> omega

/-- **Rows 0 and 12172 fall** on the bounded-even-run family, with the literal horizons. -/
theorem falls {h w k y : ℕ} (hh : 400 ≤ h) (hv : 2 ^ h * w = 17 + 243 * k)
    (pre : 5 * (3 ^ (h + 2) * w - 1) = 4 + 8 ^ (h / 3) * y)
    (free : ∀ j, h / 3 ≤ j → j < h / 3 + 2 * h / 15 →
      OneOddTriple (shortcutStep^[3 * j] (3 ^ (h + 2) * w - 1)))
    (mlo : 3 * (h / 3 + 2 * h / 15) + 4 ≤ Nat.log2 w + 1) :
    shortcutStep^[h + 6 + (3 * (h / 3 + 2 * h / 15) - 6)] (4 * (10 + 144 * k) - 1)
        < 4 * (10 + 144 * k) - 1 ∧
      shortcutStep^[h + 1 + (3 * (h / 3 + 2 * h / 15) - 6)] (2 ^ (h + 1) * w - 1)
        < 2 ^ (h + 1) * w - 1 ∧
      2 ^ (h + 5 + (3 * (h / 3 + 2 * h / 15) - 6)) ≤ 4 * (10 + 144 * k) - 1 ∧
      2 ^ (h + (3 * (h / 3 + 2 * h / 15) - 6)) ≤ 2 ^ (h + 1) * w - 1 := by
  set a := h / 3 with ha
  set b := 2 * h / 15 with hb
  set X := 3 ^ (h + 2) * w - 1 with hX
  set c := 3 * (a + b) - 6 with hc
  have b2 : 2 ≤ b := by omega
  have a1 : 1 ≤ a := by omega
  have wne : w ≠ 0 := by rintro rfl; simp at mlo
  have wbig : 2 ^ (c + 9) ≤ w :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le wne)
  have wpos : 0 < w := Nat.pos_of_ne_zero wne
  -- payment and the two triples before n
  have pay := payment hh hv pre free
  have t1 := triple_lt (free (a + b - 2) (by omega) (by omega))
  have t2 := triple_lt (free (a + b - 1) (by omega) (by omega))
  rw [← iterate_add_apply, show 3 + 3 * (a + b - 2) = 3 * (a + b - 1) by omega] at t1
  rw [← iterate_add_apply, show 3 + 3 * (a + b - 1) = 3 * (a + b) by omega] at t2
  rw [show 3 * (a + b - 2) = c by omega] at t1
  have small : 9 * 196609 * shortcutStep^[c] X < 64 * (10 + 144 * k) := by
    nlinarith
  -- 4 ∣ X from the prefix
  have h4 : X % 4 = 0 := by
    have e8 : 8 ^ a = 8 ^ (a - 1) * 8 := by rw [← pow_succ, Nat.sub_add_cancel a1]
    have : 8 ^ a * y = 8 * (8 ^ (a - 1) * y) := by rw [e8]; ring
    rw [this] at pre
    omega
  have hXY : X = 3 * (3 ^ (h + 1) * w - 1) + 2 := by
    have : 1 ≤ 3 ^ (h + 1) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [hX, pow_succ]
    have : 3 ^ (h + 1) * 3 * w = 3 * (3 ^ (h + 1) * w) := by ring
    omega
  have mg := merge hXY h4
  -- both sources reach T^c X
  have r0 : shortcutStep^[h + 6 + c] (4 * (10 + 144 * k) - 1) = shortcutStep^[c] X := by
    rw [add_comm (h + 6) c, iterate_add_apply, row0_walk hv]
  have r1 : shortcutStep^[h + 1 + c] (2 ^ (h + 1) * w - 1) = shortcutStep^[c] X := by
    rw [add_comm (h + 1) c, iterate_add_apply, row1_walk,
      show c = (c - 2) + 2 by omega, iterate_add_apply, mg, ← iterate_add_apply]
  have P : 512 * (2 ^ h * 2 ^ c) ≤ 2 ^ h * w := by
    calc 512 * (2 ^ h * 2 ^ c) = 2 ^ h * 2 ^ (c + 9) := by rw [pow_add]; ring
      _ ≤ 2 ^ h * w := Nat.mul_le_mul_left _ wbig
  rw [r0, r1]
  generalize shortcutStep^[c] X = t at small
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · have : 2 ^ (h + 1) * w = 2 * (17 + 243 * k) := by rw [pow_succ, ← hv]; ring
    omega
  · have e : 2 ^ (h + 5 + c) = 32 * (2 ^ h * 2 ^ c) := by rw [pow_add, pow_add]; ring
    rw [e]
    have : 1 ≤ 2 ^ h * 2 ^ c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · have e : 2 ^ (h + c) = 2 ^ h * 2 ^ c := pow_add _ _ _
    have : 2 ^ (h + 1) * w = 2 * (2 ^ h * w) := by rw [pow_succ]; ring
    rw [e, this]
    have : 1 ≤ 2 ^ h * 2 ^ c := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega

#print axioms falls

end CollatzConjecture.BoundedEvenRunsFalls
