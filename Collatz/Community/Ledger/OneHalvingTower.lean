import Mathlib
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.ShortcutBasics

/-!
# The one-halving exit of the signed minus-five line (S30, `u ≡ 3 mod 4`)

Setting of `PowerPairedEcho.residual`: `m + 5 = 2^(3h) u` and `N = 3^(2h) u`, so that
`T^(3h) m = N - 5` and `T^(3h) (m - 2) = N - 7`. This file treats `N ≡ 3 mod 4`, where
`N - 5` has exactly one halving (note n-91b2812b46).

* `tower_meet`, `tower_low`: if `N = 2^(k+3) s + 3` and `B = 3^(k+1) s ≡ 3 mod 4`, then
  `m` and `m - 2` meet at clock `3h + k + 5`, so every shortcut-invariant label true
  below `m` is true at `m`.
* `tower_high`: if instead `B ≡ 1 mod 4`, then `m` has exactly the label of `N - 4`.
  This is the clause a second donor must pay on the tower family.
* `gap_two_low`: on `N mod 16 = 15`, `N mod 32 = 11`, `N mod 64 = 51`, `N mod 128 = 35`,
  `N mod 256 = 195` and `N mod 512 = 131` the points `m` and `m - 2` meet.

`merge_low` restates `OwnerRestartMerge.merge_two_steps`, kept local to avoid that import.
The hypotheses `f` and `early` are `Inv P` and `First.earlier`; with `First.missing` each
`_low` theorem excludes the class at a first failure. Arithmetic only: the S30 Walk prices
of `PowerAdjacentRoom.joint_iff` are not revisited here.
-/

namespace CollatzConjecture.OneHalvingTower

open Function

/-! ## The signed periods -/

theorem five_period {x : ℕ} (hx : 0 < x) : shortcutStep^[3] (8 * x - 5) = 9 * x - 5 := by
  have h1 : shortcutStep (8 * x - 5) = 12 * x - 7 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
  have h2 : shortcutStep (12 * x - 7) = 18 * x - 10 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
  have h3 : shortcutStep (18 * x - 10) = 9 * x - 5 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  show shortcutStep (shortcutStep (shortcutStep (8 * x - 5))) = _
  rw [h1, h2, h3]

theorem seven_period {x : ℕ} (hx : 0 < x) : shortcutStep^[3] (8 * x - 7) = 9 * x - 7 := by
  have h1 : shortcutStep (8 * x - 7) = 12 * x - 10 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
  have h2 : shortcutStep (12 * x - 10) = 6 * x - 5 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  have h3 : shortcutStep (6 * x - 5) = 9 * x - 7 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
  show shortcutStep (shortcutStep (shortcutStep (8 * x - 7))) = _
  rw [h1, h2, h3]

theorem five_periods (h : ℕ) {x : ℕ} (hx : 0 < x) :
    shortcutStep^[3 * h] (8 ^ h * x - 5) = 9 ^ h * x - 5 := by
  induction h generalizing x with
  | zero => simp
  | succ h ih =>
    rw [show 3 * (h + 1) = 3 * h + 3 by ring, iterate_add_apply,
      show 8 ^ (h + 1) * x = 8 * (8 ^ h * x) by ring,
      five_period (Nat.mul_pos (by positivity) hx),
      show 9 * (8 ^ h * x) = 8 ^ h * (9 * x) by ring, ih (by omega),
      show 9 ^ h * (9 * x) = 9 ^ (h + 1) * x by ring]

theorem seven_periods (h : ℕ) {x : ℕ} (hx : 0 < x) :
    shortcutStep^[3 * h] (8 ^ h * x - 7) = 9 ^ h * x - 7 := by
  induction h generalizing x with
  | zero => simp
  | succ h ih =>
    rw [show 3 * (h + 1) = 3 * h + 3 by ring, iterate_add_apply,
      show 8 ^ (h + 1) * x = 8 * (8 ^ h * x) by ring,
      seven_period (Nat.mul_pos (by positivity) hx),
      show 9 * (8 ^ h * x) = 8 ^ h * (9 * x) by ring, ih (by omega),
      show 9 ^ h * (9 * x) = 9 ^ (h + 1) * x by ring]

theorem pow_eight (h : ℕ) : (2 : ℕ) ^ (3 * h) = 8 ^ h := by rw [pow_mul]; norm_num

theorem pow_nine (h : ℕ) : (3 : ℕ) ^ (2 * h) = 9 ^ h := by rw [pow_mul]; norm_num

/-- The exit of `m`. -/
theorem exit_m {m h u : ℕ} (hu : 0 < u) (g : m + 5 = 2 ^ (3 * h) * u) :
    shortcutStep^[3 * h] m = 3 ^ (2 * h) * u - 5 := by
  rw [pow_eight] at g
  rw [pow_nine, show m = 8 ^ h * u - 5 by omega]
  exact five_periods h hu

/-- The exit of `m - 2`. -/
theorem exit_two {m h u : ℕ} (hu : 0 < u) (g : m + 5 = 2 ^ (3 * h) * u) :
    shortcutStep^[3 * h] (m - 2) = 3 ^ (2 * h) * u - 7 := by
  rw [pow_eight] at g
  rw [pow_nine, show m - 2 = 8 ^ h * u - 7 by omega]
  exact seven_periods h hu

theorem three_le {m h u : ℕ} (hh : 1 ≤ h) (hu : 0 < u) (g : m + 5 = 2 ^ (3 * h) * u) :
    3 ≤ m ∧ 9 ≤ 3 ^ (2 * h) * u := by
  have a : 8 ≤ 2 ^ (3 * h) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : 9 ≤ 3 ^ (2 * h) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a' := Nat.mul_le_mul a (show 1 ≤ u by omega)
  have b' := Nat.mul_le_mul b (show 1 ≤ u by omega)
  omega

/-! ## The tower family `N = 2^(k+3) s + 3` -/

theorem tower_five (k : ℕ) {s : ℕ} (hs : 0 < s) :
    shortcutStep^[k + 3] (2 ^ (k + 3) * s - 2) = 3 * (3 ^ (k + 1) * s) - 1 := by
  have hp : 0 < 2 ^ (k + 2) * s := Nat.mul_pos (by positivity) hs
  have h1 : shortcutStep (2 ^ (k + 3) * s - 2) = 2 ^ (k + 2) * s - 1 := by
    rw [show 2 ^ (k + 3) * s = 2 * (2 ^ (k + 2) * s) by ring,
      shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  rw [show k + 3 = (k + 2) + 1 by ring, iterate_succ_apply, h1,
    shortcutIterate_two_pow_mul_sub_one (k + 2) s,
    show 3 * (3 ^ (k + 1) * s) = 3 ^ (k + 2) * s by ring]

theorem tower_seven (k : ℕ) {s : ℕ} (hs : 0 < s) :
    shortcutStep^[k + 3] (2 ^ (k + 3) * s - 4) = 3 ^ (k + 1) * s - 1 := by
  have hp : 0 < 2 ^ (k + 1) * s := Nat.mul_pos (by positivity) hs
  have h1 : shortcutStep (2 ^ (k + 3) * s - 4) = 2 * (2 ^ (k + 1) * s) - 2 := by
    rw [show 2 ^ (k + 3) * s = 4 * (2 ^ (k + 1) * s) by ring,
      shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  have h2 : shortcutStep (2 * (2 ^ (k + 1) * s) - 2) = 2 ^ (k + 1) * s - 1 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  rw [show k + 3 = (k + 1) + 1 + 1 by ring, iterate_succ_apply, iterate_succ_apply, h1, h2,
    shortcutIterate_two_pow_mul_sub_one (k + 1) s]

theorem tower_four (k s : ℕ) :
    shortcutStep^[k + 3] (2 ^ (k + 3) * s - 1) = 9 * (3 ^ (k + 1) * s) - 1 := by
  rw [shortcutIterate_two_pow_mul_sub_one (k + 3) s,
    show 9 * (3 ^ (k + 1) * s) = 3 ^ (k + 3) * s by ring]

/-- `3B - 1` meets `B - 1` when `B ≡ 3 mod 4`. -/
theorem merge_low {B : ℕ} (hB : B % 4 = 3) :
    shortcutStep^[2] (3 * B - 1) = shortcutStep^[2] (B - 1) := by
  show shortcutStep (shortcutStep (3 * B - 1)) = shortcutStep (shortcutStep (B - 1))
  rw [shortcutStep_of_mod_two_eq_zero (n := 3 * B - 1) (by omega),
    shortcutStep_of_mod_two_eq_zero (n := (3 * B - 1) / 2) (by omega),
    shortcutStep_of_mod_two_eq_zero (n := B - 1) (by omega),
    shortcutStep_of_mod_two_eq_one (n := (B - 1) / 2) (by omega)]
  omega

/-- `3B - 1` meets `9B - 1` when `B ≡ 1 mod 4`. -/
theorem merge_high {B : ℕ} (hB : B % 4 = 1) :
    shortcutStep^[2] (3 * B - 1) = shortcutStep^[2] (9 * B - 1) := by
  show shortcutStep (shortcutStep (3 * B - 1)) = shortcutStep (shortcutStep (9 * B - 1))
  rw [shortcutStep_of_mod_two_eq_zero (n := 3 * B - 1) (by omega),
    shortcutStep_of_mod_two_eq_one (n := (3 * B - 1) / 2) (by omega),
    shortcutStep_of_mod_two_eq_zero (n := 9 * B - 1) (by omega),
    shortcutStep_of_mod_two_eq_zero (n := (9 * B - 1) / 2) (by omega)]
  omega

theorem tower_meet {m h u k s : ℕ} (hu : 0 < u) (hs : 0 < s)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (k + 3) * s + 3)
    (hB : (3 ^ (k + 1) * s) % 4 = 3) :
    shortcutStep^[2 + (k + 3) + 3 * h] m = shortcutStep^[2 + (k + 3) + 3 * h] (m - 2) := by
  have e1 : shortcutStep^[3 * h] m = 2 ^ (k + 3) * s - 2 := by rw [exit_m hu g]; omega
  have e2 : shortcutStep^[3 * h] (m - 2) = 2 ^ (k + 3) * s - 4 := by
    rw [exit_two hu g]; omega
  simp only [iterate_add_apply, e1, e2, tower_five k hs, tower_seven k hs]
  exact merge_low hB

/-- **Tower family, lower neighbour.** -/
theorem tower_low {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u k s : ℕ} (hh : 1 ≤ h) (hu : 0 < u) (hs : 0 < s)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (k + 3) * s + 3)
    (hB : (3 ^ (k + 1) * s) % 4 = 3) (early : ∀ y, 0 < y → y < m → P y) : P m := by
  have m3 := (three_le hh hu g).1
  rw [invariantLabel_of_meet f (tower_meet hu hs g hN hB)]
  exact early _ (by omega) (by omega)

/-- **Tower family, upper neighbour.** Here `m` carries the label of `N - 4`. -/
theorem tower_high {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u k s : ℕ} (hu : 0 < u) (hs : 0 < s)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (k + 3) * s + 3)
    (hB : (3 ^ (k + 1) * s) % 4 = 1) : P m ↔ P (3 ^ (2 * h) * u - 4) := by
  have e1 : shortcutStep^[3 * h] m = 2 ^ (k + 3) * s - 2 := by rw [exit_m hu g]; omega
  have q : shortcutStep^[2 + (k + 3) + 3 * h] m =
      shortcutStep^[2 + (k + 3)] (3 ^ (2 * h) * u - 4) := by
    rw [show 3 ^ (2 * h) * u - 4 = 2 ^ (k + 3) * s - 1 by omega]
    simp only [iterate_add_apply, e1, tower_five k hs, tower_four k s]
    exact merge_high hB
  exact invariantLabel_of_meet f q

/-! ## Six gap-two classes -/

theorem gap_two_of {a k : ℕ} (ha : 7 ≤ a)
    (hT : shortcutStep^[k] (a - 5) = shortcutStep^[k] (a - 7))
    (hS : shortcutSlope k (a - 5) = shortcutSlope k (a - 7)) (t : ℕ) :
    shortcutStep^[k] (a + 2 ^ k * t - 5) = shortcutStep^[k] (a + 2 ^ k * t - 7) := by
  rw [show a + 2 ^ k * t - 5 = (a - 5) + 2 ^ k * t by omega,
    show a + 2 ^ k * t - 7 = (a - 7) + 2 ^ k * t by omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow, hT, hS]

theorem gap_two {N : ℕ}
    (c : N % 16 = 15 ∨ N % 32 = 11 ∨ N % 64 = 51 ∨ N % 128 = 35 ∨ N % 256 = 195 ∨
      N % 512 = 131) :
    ∃ j, shortcutStep^[j] (N - 5) = shortcutStep^[j] (N - 7) := by
  rcases c with c | c | c | c | c | c
  · have e := gap_two_of (a := 15) (k := 4) (by norm_num) (by decide) (by decide) (N / 16)
    rw [show 15 + 2 ^ 4 * (N / 16) = N by omega] at e
    exact ⟨4, e⟩
  · have e := gap_two_of (a := 11) (k := 5) (by norm_num) (by decide) (by decide) (N / 32)
    rw [show 11 + 2 ^ 5 * (N / 32) = N by omega] at e
    exact ⟨5, e⟩
  · have e := gap_two_of (a := 51) (k := 6) (by norm_num) (by decide) (by decide) (N / 64)
    rw [show 51 + 2 ^ 6 * (N / 64) = N by omega] at e
    exact ⟨6, e⟩
  · have e := gap_two_of (a := 35) (k := 7) (by norm_num) (by decide) (by decide) (N / 128)
    rw [show 35 + 2 ^ 7 * (N / 128) = N by omega] at e
    exact ⟨7, e⟩
  · have e := gap_two_of (a := 195) (k := 8) (by norm_num) (by decide) (by decide) (N / 256)
    rw [show 195 + 2 ^ 8 * (N / 256) = N by omega] at e
    exact ⟨8, e⟩
  · have e := gap_two_of (a := 131) (k := 9) (by norm_num) (by decide) (by decide) (N / 512)
    rw [show 131 + 2 ^ 9 * (N / 512) = N by omega] at e
    exact ⟨9, e⟩

/-- **Six gap-two classes of the one-halving exit.** -/
theorem gap_two_low {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u : ℕ} (hh : 1 ≤ h) (hu : 0 < u) (g : m + 5 = 2 ^ (3 * h) * u)
    (c : (3 ^ (2 * h) * u) % 16 = 15 ∨ (3 ^ (2 * h) * u) % 32 = 11 ∨
      (3 ^ (2 * h) * u) % 64 = 51 ∨ (3 ^ (2 * h) * u) % 128 = 35 ∨
      (3 ^ (2 * h) * u) % 256 = 195 ∨ (3 ^ (2 * h) * u) % 512 = 131)
    (early : ∀ y, 0 < y → y < m → P y) : P m := by
  have m3 := (three_le hh hu g).1
  obtain ⟨j, e⟩ := gap_two c
  have q : shortcutStep^[j + 3 * h] m = shortcutStep^[j + 3 * h] (m - 2) := by
    rw [iterate_add_apply, iterate_add_apply, exit_m hu g, exit_two hu g, e]
  rw [invariantLabel_of_meet f q]
  exact early _ (by omega) (by omega)

#print axioms five_periods
#print axioms seven_periods
#print axioms exit_m
#print axioms exit_two
#print axioms tower_five
#print axioms tower_seven
#print axioms tower_four
#print axioms merge_low
#print axioms merge_high
#print axioms tower_meet
#print axioms tower_low
#print axioms tower_high
#print axioms gap_two
#print axioms gap_two_low

end CollatzConjecture.OneHalvingTower
