import Collatz.Ledger.ShortcutDualFlux

/-!
# 9013 arms: tower-exit identities and in-budget lower bounds

Part lean-94c537805ab7. For the B arm `144 * 2^E - 134` and the U arm `1296 * 2^E - 1207`:

* `tower_B` : `shortcutStep^[14 + 11k] (144 * 2^E - 134) = 3^(9+7k) * 2^(E-10-11k) - 17` when `11k + 10 ≤ E`;
* `tower_U` : `shortcutStep^[20 + 3k] (1296 * 2^E - 1207) = 3^(12+2k) * 2^(E-16-3k) - 7` when `3k + 16 ≤ E`;
* `lower_B` : `3^9 * 2^(E-10) - 17 ≤ shortcutStep^[h] (144 * 2^E - 134)` for `20 ≤ E`, `h ≤ E + 4`;
* `lower_U` : `5 * 2^E ≤ shortcutStep^[h] (1296 * 2^E - 1207)` for `20 ≤ E`, `h ≤ E + 4`.

Method: explicit 14- and 20-step prefixes (germs -134 → -17 and -1207 → -7), the -17 lap
`T^[11] (2048 A - 17) = 2187 A - 17` and the -7 lap `T^[3] (8 A - 7) = 9 A - 7`, with every partial
lap computed exactly.
-/

namespace CollatzConjecture
namespace Arm9013TowerExits

theorem T_odd' {x y : ℕ} (h : 2 * y = 3 * x + 1) (hx : x % 2 = 1) : shortcutStep x = y := by
  have ho : ¬ Even x := by
    rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact hx
  unfold shortcutStep
  rw [if_neg ho]
  omega

theorem T_even' {x y : ℕ} (h : x = 2 * y) : shortcutStep x = y := by
  have he : Even x := ⟨y, by omega⟩
  unfold shortcutStep
  rw [if_pos he]
  omega

/-! ## The -17 lap (B arm) -/
theorem lapB_0 (A : ℕ) : shortcutStep^[0] (1 * A - 17) = 1 * A - 17 := rfl

theorem lapB_1 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[1] (2 * A - 17) = 3 * A - 25 := by
  rw [Function.iterate_succ_apply', show (2 : ℕ) * A = 1 * (2 * A) by ring,
    lapB_0 (2 * A)]
  exact T_odd' (by omega) (by omega)

theorem lapB_2 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[2] (4 * A - 17) = 9 * A - 37 := by
  rw [Function.iterate_succ_apply', show (4 : ℕ) * A = 2 * (2 * A) by ring,
    lapB_1 (2 * A) (by omega)]
  exact T_odd' (by omega) (by omega)

theorem lapB_3 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[3] (8 * A - 17) = 27 * A - 55 := by
  rw [Function.iterate_succ_apply', show (8 : ℕ) * A = 4 * (2 * A) by ring,
    lapB_2 (2 * A) (by omega)]
  exact T_odd' (by omega) (by omega)

theorem lapB_4 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[4] (16 * A - 17) = 81 * A - 82 := by
  rw [Function.iterate_succ_apply', show (16 : ℕ) * A = 8 * (2 * A) by ring,
    lapB_3 (2 * A) (by omega)]
  exact T_odd' (by omega) (by omega)

theorem lapB_5 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[5] (32 * A - 17) = 81 * A - 41 := by
  rw [Function.iterate_succ_apply', show (32 : ℕ) * A = 16 * (2 * A) by ring,
    lapB_4 (2 * A) (by omega)]
  exact T_even' (by omega)

theorem lapB_6 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[6] (64 * A - 17) = 243 * A - 61 := by
  rw [Function.iterate_succ_apply', show (64 : ℕ) * A = 32 * (2 * A) by ring,
    lapB_5 (2 * A) (by omega)]
  exact T_odd' (by omega) (by omega)

theorem lapB_7 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[7] (128 * A - 17) = 729 * A - 91 := by
  rw [Function.iterate_succ_apply', show (128 : ℕ) * A = 64 * (2 * A) by ring,
    lapB_6 (2 * A) (by omega)]
  exact T_odd' (by omega) (by omega)

theorem lapB_8 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[8] (256 * A - 17) = 2187 * A - 136 := by
  rw [Function.iterate_succ_apply', show (256 : ℕ) * A = 128 * (2 * A) by ring,
    lapB_7 (2 * A) (by omega)]
  exact T_odd' (by omega) (by omega)

theorem lapB_9 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[9] (512 * A - 17) = 2187 * A - 68 := by
  rw [Function.iterate_succ_apply', show (512 : ℕ) * A = 256 * (2 * A) by ring,
    lapB_8 (2 * A) (by omega)]
  exact T_even' (by omega)

theorem lapB_10 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[10] (1024 * A - 17) = 2187 * A - 34 := by
  rw [Function.iterate_succ_apply', show (1024 : ℕ) * A = 512 * (2 * A) by ring,
    lapB_9 (2 * A) (by omega)]
  exact T_even' (by omega)

theorem lapB_11 (A : ℕ) (hA : 32 ≤ A) :
    shortcutStep^[11] (2048 * A - 17) = 2187 * A - 17 := by
  rw [Function.iterate_succ_apply', show (2048 : ℕ) * A = 1024 * (2 * A) by ring,
    lapB_10 (2 * A) (by omega)]
  exact T_even' (by omega)

/-! ## The -7 lap (U arm) -/
theorem lapU_0 (A : ℕ) : shortcutStep^[0] (1 * A - 7) = 1 * A - 7 := rfl

theorem lapU_1 (A : ℕ) (hA : 8 ≤ A) :
    shortcutStep^[1] (2 * A - 7) = 3 * A - 10 := by
  rw [Function.iterate_succ_apply', show (2 : ℕ) * A = 1 * (2 * A) by ring,
    lapU_0 (2 * A)]
  exact T_odd' (by omega) (by omega)

theorem lapU_2 (A : ℕ) (hA : 8 ≤ A) :
    shortcutStep^[2] (4 * A - 7) = 3 * A - 5 := by
  rw [Function.iterate_succ_apply', show (4 : ℕ) * A = 2 * (2 * A) by ring,
    lapU_1 (2 * A) (by omega)]
  exact T_even' (by omega)

theorem lapU_3 (A : ℕ) (hA : 8 ≤ A) :
    shortcutStep^[3] (8 * A - 7) = 9 * A - 7 := by
  rw [Function.iterate_succ_apply', show (8 : ℕ) * A = 4 * (2 * A) by ring,
    lapU_2 (2 * A) (by omega)]
  exact T_odd' (by omega) (by omega)

/-! ## The 14-step B prefix: germ -134 → -17 -/
theorem preB_0 (Y : ℕ) : shortcutStep^[0] (147456 * Y - 134) = 147456 * Y - 134 := rfl

theorem preB_1 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[1] (147456 * Y - 134) = 73728 * Y - 67 := by
  rw [Function.iterate_succ_apply', preB_0 Y]
  exact T_even' (by omega)

theorem preB_2 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[2] (147456 * Y - 134) = 110592 * Y - 100 := by
  rw [Function.iterate_succ_apply', preB_1 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preB_3 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[3] (147456 * Y - 134) = 55296 * Y - 50 := by
  rw [Function.iterate_succ_apply', preB_2 Y hY]
  exact T_even' (by omega)

theorem preB_4 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[4] (147456 * Y - 134) = 27648 * Y - 25 := by
  rw [Function.iterate_succ_apply', preB_3 Y hY]
  exact T_even' (by omega)

theorem preB_5 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[5] (147456 * Y - 134) = 41472 * Y - 37 := by
  rw [Function.iterate_succ_apply', preB_4 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preB_6 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[6] (147456 * Y - 134) = 62208 * Y - 55 := by
  rw [Function.iterate_succ_apply', preB_5 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preB_7 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[7] (147456 * Y - 134) = 93312 * Y - 82 := by
  rw [Function.iterate_succ_apply', preB_6 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preB_8 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[8] (147456 * Y - 134) = 46656 * Y - 41 := by
  rw [Function.iterate_succ_apply', preB_7 Y hY]
  exact T_even' (by omega)

theorem preB_9 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[9] (147456 * Y - 134) = 69984 * Y - 61 := by
  rw [Function.iterate_succ_apply', preB_8 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preB_10 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[10] (147456 * Y - 134) = 104976 * Y - 91 := by
  rw [Function.iterate_succ_apply', preB_9 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preB_11 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[11] (147456 * Y - 134) = 157464 * Y - 136 := by
  rw [Function.iterate_succ_apply', preB_10 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preB_12 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[12] (147456 * Y - 134) = 78732 * Y - 68 := by
  rw [Function.iterate_succ_apply', preB_11 Y hY]
  exact T_even' (by omega)

theorem preB_13 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[13] (147456 * Y - 134) = 39366 * Y - 34 := by
  rw [Function.iterate_succ_apply', preB_12 Y hY]
  exact T_even' (by omega)

theorem preB_14 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[14] (147456 * Y - 134) = 19683 * Y - 17 := by
  rw [Function.iterate_succ_apply', preB_13 Y hY]
  exact T_even' (by omega)

/-! ## The 20-step U prefix: germ -1207 → -7 -/
theorem preU_0 (Y : ℕ) : shortcutStep^[0] (84934656 * Y - 1207) = 84934656 * Y - 1207 := rfl

theorem preU_1 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[1] (84934656 * Y - 1207) = 127401984 * Y - 1810 := by
  rw [Function.iterate_succ_apply', preU_0 Y]
  exact T_odd' (by omega) (by omega)

theorem preU_2 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[2] (84934656 * Y - 1207) = 63700992 * Y - 905 := by
  rw [Function.iterate_succ_apply', preU_1 Y hY]
  exact T_even' (by omega)

theorem preU_3 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[3] (84934656 * Y - 1207) = 95551488 * Y - 1357 := by
  rw [Function.iterate_succ_apply', preU_2 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preU_4 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[4] (84934656 * Y - 1207) = 143327232 * Y - 2035 := by
  rw [Function.iterate_succ_apply', preU_3 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preU_5 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[5] (84934656 * Y - 1207) = 214990848 * Y - 3052 := by
  rw [Function.iterate_succ_apply', preU_4 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preU_6 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[6] (84934656 * Y - 1207) = 107495424 * Y - 1526 := by
  rw [Function.iterate_succ_apply', preU_5 Y hY]
  exact T_even' (by omega)

theorem preU_7 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[7] (84934656 * Y - 1207) = 53747712 * Y - 763 := by
  rw [Function.iterate_succ_apply', preU_6 Y hY]
  exact T_even' (by omega)

theorem preU_8 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[8] (84934656 * Y - 1207) = 80621568 * Y - 1144 := by
  rw [Function.iterate_succ_apply', preU_7 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preU_9 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[9] (84934656 * Y - 1207) = 40310784 * Y - 572 := by
  rw [Function.iterate_succ_apply', preU_8 Y hY]
  exact T_even' (by omega)

theorem preU_10 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[10] (84934656 * Y - 1207) = 20155392 * Y - 286 := by
  rw [Function.iterate_succ_apply', preU_9 Y hY]
  exact T_even' (by omega)

theorem preU_11 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[11] (84934656 * Y - 1207) = 10077696 * Y - 143 := by
  rw [Function.iterate_succ_apply', preU_10 Y hY]
  exact T_even' (by omega)

theorem preU_12 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[12] (84934656 * Y - 1207) = 15116544 * Y - 214 := by
  rw [Function.iterate_succ_apply', preU_11 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preU_13 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[13] (84934656 * Y - 1207) = 7558272 * Y - 107 := by
  rw [Function.iterate_succ_apply', preU_12 Y hY]
  exact T_even' (by omega)

theorem preU_14 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[14] (84934656 * Y - 1207) = 11337408 * Y - 160 := by
  rw [Function.iterate_succ_apply', preU_13 Y hY]
  exact T_odd' (by omega) (by omega)

theorem preU_15 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[15] (84934656 * Y - 1207) = 5668704 * Y - 80 := by
  rw [Function.iterate_succ_apply', preU_14 Y hY]
  exact T_even' (by omega)

theorem preU_16 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[16] (84934656 * Y - 1207) = 2834352 * Y - 40 := by
  rw [Function.iterate_succ_apply', preU_15 Y hY]
  exact T_even' (by omega)

theorem preU_17 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[17] (84934656 * Y - 1207) = 1417176 * Y - 20 := by
  rw [Function.iterate_succ_apply', preU_16 Y hY]
  exact T_even' (by omega)

theorem preU_18 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[18] (84934656 * Y - 1207) = 708588 * Y - 10 := by
  rw [Function.iterate_succ_apply', preU_17 Y hY]
  exact T_even' (by omega)

theorem preU_19 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[19] (84934656 * Y - 1207) = 354294 * Y - 5 := by
  rw [Function.iterate_succ_apply', preU_18 Y hY]
  exact T_even' (by omega)

theorem preU_20 (Y : ℕ) (hY : 1 ≤ Y) :
    shortcutStep^[20] (84934656 * Y - 1207) = 531441 * Y - 7 := by
  rw [Function.iterate_succ_apply', preU_19 Y hY]
  exact T_odd' (by omega) (by omega)

/-! ## Towers -/

theorem blocksB : ∀ k c : ℕ, 32 ≤ c →
    shortcutStep^[11 * k] (2048 ^ k * c - 17) = 2187 ^ k * c - 17
  | 0, c, _ => by simp
  | k + 1, c, hc => by
    have h1 : 1 ≤ 2048 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have hA : 32 ≤ 2048 ^ k * c := by nlinarith
    rw [show 11 * (k + 1) = 11 * k + 11 by ring, Function.iterate_add_apply,
      show 2048 ^ (k + 1) * c = 2048 * (2048 ^ k * c) by ring, lapB_11 _ hA,
      show 2187 * (2048 ^ k * c) = 2048 ^ k * (2187 * c) by ring, blocksB k (2187 * c) (by omega)]
    congr 1
    ring

theorem blocksU : ∀ k c : ℕ, 8 ≤ c →
    shortcutStep^[3 * k] (8 ^ k * c - 7) = 9 ^ k * c - 7
  | 0, c, _ => by simp
  | k + 1, c, hc => by
    have h1 : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have hA : 8 ≤ 8 ^ k * c := by nlinarith
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, Function.iterate_add_apply,
      show 8 ^ (k + 1) * c = 8 * (8 ^ k * c) by ring, lapU_3 _ hA,
      show 9 * (8 ^ k * c) = 8 ^ k * (9 * c) by ring, blocksU k (9 * c) (by omega)]
    congr 1
    ring

/-- Statement (1) of the part. -/
theorem tower_B (E k : ℕ) (h : 11 * k + 10 ≤ E) :
    shortcutStep^[14 + 11 * k] (144 * 2 ^ E - 134) = 3 ^ (9 + 7 * k) * 2 ^ (E - 10 - 11 * k) - 17 := by
  obtain ⟨m, rfl⟩ : ∃ m, E = 10 + 11 * k + m := ⟨E - 10 - 11 * k, by omega⟩
  have hY : 1 ≤ 2 ^ (11 * k + m) := Nat.one_le_two_pow
  have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have e1 : 144 * 2 ^ (10 + 11 * k + m) = 147456 * 2 ^ (11 * k + m) := by
    rw [show 10 + 11 * k + m = 10 + (11 * k + m) by ring, pow_add]; norm_num; ring
  have e2 : 19683 * 2 ^ (11 * k + m) = 2048 ^ k * (19683 * 2 ^ m) := by
    rw [pow_add, pow_mul]; norm_num; ring
  rw [e1, show 14 + 11 * k = 11 * k + 14 by ring, Function.iterate_add_apply, preB_14 _ hY, e2,
    blocksB k _ (by omega), show 10 + 11 * k + m - 10 - 11 * k = m by omega]
  congr 1
  rw [pow_add, pow_mul]; norm_num; ring

/-- Statement (2) of the part. -/
theorem tower_U (E k : ℕ) (h : 3 * k + 16 ≤ E) :
    shortcutStep^[20 + 3 * k] (1296 * 2 ^ E - 1207) = 3 ^ (12 + 2 * k) * 2 ^ (E - 16 - 3 * k) - 7 := by
  obtain ⟨m, rfl⟩ : ∃ m, E = 16 + 3 * k + m := ⟨E - 16 - 3 * k, by omega⟩
  have hY : 1 ≤ 2 ^ (3 * k + m) := Nat.one_le_two_pow
  have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have e1 : 1296 * 2 ^ (16 + 3 * k + m) = 84934656 * 2 ^ (3 * k + m) := by
    rw [show 16 + 3 * k + m = 16 + (3 * k + m) by ring, pow_add]; norm_num; ring
  have e2 : 531441 * 2 ^ (3 * k + m) = 8 ^ k * (531441 * 2 ^ m) := by
    rw [pow_add, pow_mul]; norm_num; ring
  rw [e1, show 20 + 3 * k = 3 * k + 20 by ring, Function.iterate_add_apply, preU_20 _ hY, e2,
    blocksU k _ (by omega), show 16 + 3 * k + m - 16 - 3 * k = m by omega]
  congr 1
  rw [pow_add, pow_mul]; norm_num; ring

/-! ## In-budget lower bounds -/
theorem preB_bound (j : ℕ) (hj : j ≤ 14) (Y : ℕ) (hY : 1 ≤ Y) :
    19683 * Y - 17 ≤ shortcutStep^[j] (147456 * Y - 134) := by
  interval_cases j
  · show 19683 * Y - 17 ≤ 147456 * Y - 134
    omega
  · rw [preB_1 Y hY]
    omega
  · rw [preB_2 Y hY]
    omega
  · rw [preB_3 Y hY]
    omega
  · rw [preB_4 Y hY]
    omega
  · rw [preB_5 Y hY]
    omega
  · rw [preB_6 Y hY]
    omega
  · rw [preB_7 Y hY]
    omega
  · rw [preB_8 Y hY]
    omega
  · rw [preB_9 Y hY]
    omega
  · rw [preB_10 Y hY]
    omega
  · rw [preB_11 Y hY]
    omega
  · rw [preB_12 Y hY]
    omega
  · rw [preB_13 Y hY]
    omega
  · rw [preB_14 Y hY]

theorem preU_bound (j : ℕ) (hj : j ≤ 20) (Y : ℕ) (hY : 1 ≤ Y) :
    327680 * Y ≤ shortcutStep^[j] (84934656 * Y - 1207) := by
  interval_cases j
  · show 327680 * Y ≤ 84934656 * Y - 1207
    omega
  · rw [preU_1 Y hY]
    omega
  · rw [preU_2 Y hY]
    omega
  · rw [preU_3 Y hY]
    omega
  · rw [preU_4 Y hY]
    omega
  · rw [preU_5 Y hY]
    omega
  · rw [preU_6 Y hY]
    omega
  · rw [preU_7 Y hY]
    omega
  · rw [preU_8 Y hY]
    omega
  · rw [preU_9 Y hY]
    omega
  · rw [preU_10 Y hY]
    omega
  · rw [preU_11 Y hY]
    omega
  · rw [preU_12 Y hY]
    omega
  · rw [preU_13 Y hY]
    omega
  · rw [preU_14 Y hY]
    omega
  · rw [preU_15 Y hY]
    omega
  · rw [preU_16 Y hY]
    omega
  · rw [preU_17 Y hY]
    omega
  · rw [preU_18 Y hY]
    omega
  · rw [preU_19 Y hY]
    omega
  · rw [preU_20 Y hY]
    omega

theorem lapB_partial (t : ℕ) (ht : t ≤ 11) (A : ℕ) (hA : 32 ≤ A) :
    2 ^ t * A - 17 ≤ shortcutStep^[t] (2 ^ t * A - 17) := by
  interval_cases t
  · show 1 * A - 17 ≤ (1 * A - 17)
    omega
  · rw [show (2 : ℕ) ^ 1 = 2 by norm_num, lapB_1 A hA]
    omega
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, lapB_2 A hA]
    omega
  · rw [show (2 : ℕ) ^ 3 = 8 by norm_num, lapB_3 A hA]
    omega
  · rw [show (2 : ℕ) ^ 4 = 16 by norm_num, lapB_4 A hA]
    omega
  · rw [show (2 : ℕ) ^ 5 = 32 by norm_num, lapB_5 A hA]
    omega
  · rw [show (2 : ℕ) ^ 6 = 64 by norm_num, lapB_6 A hA]
    omega
  · rw [show (2 : ℕ) ^ 7 = 128 by norm_num, lapB_7 A hA]
    omega
  · rw [show (2 : ℕ) ^ 8 = 256 by norm_num, lapB_8 A hA]
    omega
  · rw [show (2 : ℕ) ^ 9 = 512 by norm_num, lapB_9 A hA]
    omega
  · rw [show (2 : ℕ) ^ 10 = 1024 by norm_num, lapB_10 A hA]
    omega
  · rw [show (2 : ℕ) ^ 11 = 2048 by norm_num, lapB_11 A hA]
    omega

theorem lapU_partial (t : ℕ) (ht : t ≤ 3) (A : ℕ) (hA : 8 ≤ A) :
    3 * (2 ^ t * A) ≤ 4 * shortcutStep^[t] (2 ^ t * A - 7) + 20 := by
  interval_cases t
  · show 3 * (1 * A) ≤ 4 * (1 * A - 7) + 20
    omega
  · rw [show (2 : ℕ) ^ 1 = 2 by norm_num, lapU_1 A hA]
    omega
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, lapU_2 A hA]
    omega
  · rw [show (2 : ℕ) ^ 3 = 8 by norm_num, lapU_3 A hA]
    omega

theorem split_pow {c m t : ℕ} (htm : t ≤ m) : c * 2 ^ m = 2 ^ t * (c * 2 ^ (m - t)) := by
  calc c * 2 ^ m = c * 2 ^ (t + (m - t)) := by rw [Nat.add_sub_cancel' htm]
    _ = 2 ^ t * (c * 2 ^ (m - t)) := by rw [pow_add]; ring

theorem lapB_bound (t : ℕ) : ∀ m c : ℕ, 32 ≤ c → t ≤ m →
    c * 2 ^ m - 17 ≤ shortcutStep^[t] (c * 2 ^ m - 17) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro m c hc htm
  by_cases ht : t ≤ 11
  · have h1 : 1 ≤ 2 ^ (m - t) := Nat.one_le_two_pow
    have hA : 32 ≤ c * 2 ^ (m - t) := by nlinarith
    rw [split_pow htm]
    exact lapB_partial t ht _ hA
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 11 := ⟨t - 11, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 11 := ⟨m - 11, by omega⟩
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hA : 32 ≤ c * 2 ^ n := by nlinarith
    have e : c * 2 ^ (n + 11) = 2048 * (c * 2 ^ n) := by rw [pow_add]; ring
    rw [Function.iterate_add_apply, e, lapB_11 _ hA, show 2187 * (c * 2 ^ n) = 2187 * c * 2 ^ n by ring]
    have := ih s (by omega) n (2187 * c) (by omega) (by omega)
    have h2 : 2048 * (c * 2 ^ n) ≤ 2187 * c * 2 ^ n := by nlinarith
    omega

theorem lapU_bound (t : ℕ) : ∀ m c : ℕ, 8 ≤ c → t ≤ m →
    3 * (c * 2 ^ m) ≤ 4 * shortcutStep^[t] (c * 2 ^ m - 7) + 20 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro m c hc htm
  by_cases ht : t ≤ 3
  · have h1 : 1 ≤ 2 ^ (m - t) := Nat.one_le_two_pow
    have hA : 8 ≤ c * 2 ^ (m - t) := by nlinarith
    rw [split_pow htm]
    exact lapU_partial t ht _ hA
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hA : 8 ≤ c * 2 ^ n := by nlinarith
    have e : c * 2 ^ (n + 3) = 8 * (c * 2 ^ n) := by rw [pow_add]; ring
    rw [Function.iterate_add_apply, e, lapU_3 _ hA, show 9 * (c * 2 ^ n) = 9 * c * 2 ^ n by ring]
    have := ih s (by omega) n (9 * c) (by omega) (by omega)
    have h2 : 3 * (8 * (c * 2 ^ n)) ≤ 3 * (9 * c * 2 ^ n) := by nlinarith
    omega

/-- Statement (3) of the part, B arm. -/
theorem lower_B (E h : ℕ) (hE : 20 ≤ E) (hh : h ≤ E + 4) :
    3 ^ 9 * 2 ^ (E - 10) - 17 ≤ shortcutStep^[h] (144 * 2 ^ E - 134) := by
  obtain ⟨m, rfl⟩ : ∃ m, E = m + 10 := ⟨E - 10, by omega⟩
  have hY : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [show m + 10 - 10 = m by omega, show (3 : ℕ) ^ 9 = 19683 by norm_num,
    show 144 * 2 ^ (m + 10) = 147456 * 2 ^ m by rw [pow_add]; ring]
  by_cases h14 : h ≤ 14
  · exact preB_bound h h14 _ hY
  · obtain ⟨t, rfl⟩ : ∃ t, h = t + 14 := ⟨h - 14, by omega⟩
    rw [Function.iterate_add_apply, preB_14 _ hY]
    exact lapB_bound t m 19683 (by norm_num) (by omega)

/-- Statement (3) of the part, U arm. -/
theorem lower_U (E h : ℕ) (hE : 20 ≤ E) (hh : h ≤ E + 4) :
    5 * 2 ^ E ≤ shortcutStep^[h] (1296 * 2 ^ E - 1207) := by
  obtain ⟨m, rfl⟩ : ∃ m, E = m + 16 := ⟨E - 16, by omega⟩
  have hY : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [show 5 * 2 ^ (m + 16) = 327680 * 2 ^ m by rw [pow_add]; ring,
    show 1296 * 2 ^ (m + 16) = 84934656 * 2 ^ m by rw [pow_add]; ring]
  by_cases h20 : h ≤ 20
  · exact preU_bound h h20 _ hY
  · obtain ⟨t, rfl⟩ : ∃ t, h = t + 20 := ⟨h - 20, by omega⟩
    rw [Function.iterate_add_apply, preU_20 _ hY]
    have := lapU_bound t m 531441 (by norm_num) (by omega)
    omega

end Arm9013TowerExits
end CollatzConjecture

#print axioms CollatzConjecture.Arm9013TowerExits.tower_B
#print axioms CollatzConjecture.Arm9013TowerExits.tower_U
#print axioms CollatzConjecture.Arm9013TowerExits.lower_B
#print axioms CollatzConjecture.Arm9013TowerExits.lower_U
