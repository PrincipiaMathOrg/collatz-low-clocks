import Collatz.Community.Ledger.ThreeGradeLadder

/-!
# Row 224 at the original Three rank: the shell normal form at every unfunded own height

For a row-224 parent `B = 244 + 288 k` with `56 + 72 k = 2^j n` (equivalently `B = 20 + 2^(j+2) n`),
the upper arm `9 B - 1 = 179 + 9 * 2^(j+2) n` runs `j + 2` forced steps and then climbs the
escalator to a tower value `3^g w - 1`, while the lower arm `B` runs `(j + 2) + s` forced steps to a
dyadic value `1 + c 2^(V-s) w`, where `2^V w` is the shell coordinate `3^e n + theta` of the height.
This file states that equality of the two labels, for every shortcut-invariant `P`, with NO rank and
NO agreement (`Below`) hypothesis: each theorem turns one open callback into one tower comparison and
pays nothing.

One theorem per unfunded own height j = 3, ..., 19, 21, with the constants of wtower's table
(findings n-d0209f2523, `tower_nf.json`): `(e, theta, d; c, s)` per height, `tU = j + 2`,
`tL = (j + 2) + s`. The constants do NOT follow a pattern in j, so there is no single parametric
theorem: `e`, `theta` and the odd-step counts come from the shortcut orbits of 179 and of 20, which
are irregular (for example `theta` is 17, 77, 13, 7, 31, 5, 23, 13, 19, 1, 5, 7, 11, 7, 1, 5, 1, 1).
What IS uniform, and is what makes every proof below the same five lines, is the shape:
`tU = j + 2`, `tL = (j + 2) + s`, and `x = 3^e n + theta` with the wall point `nu = -theta/3^e`.

Mechanism, per height, with `n = 2^s t + n0` and `D = 2^(V-s) w = 3^e t + D0` (both forced by the
shell equation):
* lower arm: `ThreeGradeLadder.affine_run` at `k = tL` on the constant `20 + 2^(j+2) n0`, whose run
  and odd count are closed numerals (`decide`), giving `P B <-> P (1 + c D)`;
* upper arm: the same run at `k = j + 2 + (shift - 1)` gives `2^(V - shift + 1) (3^r w) - 1`, and the
  escalator `odd_run` lifts it to `3^(V+d) w - 1`.

Every identity was replayed on 200 real parents per height (3,600 parents, shells `V = s .. s + 40`,
0 violations) before this file was written. The shells are `V >= s`; the table of n-d0209f2523 quotes
`V >= s + 1`, which is not needed here.

No callback is proved: this is a normal form of an open one. Companion files: `ThreeRow303EvenShellForm`,
`ThreeRow303OddShellForm`, `ThreeRow314ShellForm`, `TowerJumpIsCollatz`.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.ThreeRow224ShellForm

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih (shortcutStep x))

/-- One escalator step, from the public step lemmas of `ThreeGradeLadder` (no definition is unfolded). -/
private theorem odd_step (X : ℕ) (hX : 0 < X) : shortcutStep (2 * X - 1) = 3 * X - 1 := by
  have h1 : shortcutStep 1 = 2 := by simpa using ThreeGradeLadder.step_one_two 0
  have e1 : 2 * X - 1 = 1 + 2 * (X - 1) := by omega
  rw [e1, ThreeGradeLadder.step_odd_add 1 (X - 1) (by norm_num), h1]
  omega

/-- The escalator `T^i (2^i u - 1) = 3^i u - 1` (`odd_shift`), reproved here to keep one import. -/
private theorem odd_run (i u : ℕ) (hu : 0 < u) :
    shortcutStep^[i] (2 ^ i * u - 1) = 3 ^ i * u - 1 := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have s1 : shortcutStep (2 ^ (i + 1) * u - 1) = 2 ^ i * (3 * u) - 1 := by
      have hpos : 0 < 2 ^ i * u := Nat.mul_pos (by positivity) hu
      have hX : 2 ^ (i + 1) * u = 2 * (2 ^ i * u) := by ring
      have hY : 2 ^ i * (3 * u) = 3 * (2 ^ i * u) := by ring
      rw [hX, hY]
      exact odd_step _ hpos
    rw [s1, ih (3 * u) (by omega), show (3 : ℕ) ^ i * (3 * u) = 3 ^ (i + 1) * u from by ring]

/-- **Row 224, own height j = 3, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^3 n`, that is `B = 20 + 2^5 n`; write `3^3 n + 17 = 2^V w` with `V >= 3`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-3) w` with the
tower value `3^(V + 2) w - 1`. Lower arm: 8 forced steps. Upper arm: 5 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j3_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 3 * n) (hx : 3 ^ 3 * n + 17 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 3 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 3) * w) ↔ P (3 ^ (V + 2) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 3 := ⟨V - 3, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 27 * n + 17 = 8 * D := by
    rw [hD]
    calc 27 * n + 17 = 3 ^ 3 * n + 17 := by norm_num
      _ = 2 ^ (v + 3) * w := hx
      _ = 8 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 8 * n := by
    have e0 : (2 : ℕ) ^ 3 = 8 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 8 * t + 5 := ⟨n / 8, by clear hB2 hD hw; omega⟩
  have hDt : D = 27 * t + 19 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 180 + 2 ^ 8 * t := by
    have e1 : (2 : ℕ) ^ 8 = 256 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 1619 + 2 ^ 5 * (72 * t) := by
    have e1 : (2 : ℕ) ^ 8 = 256 := by norm_num
    have e2 : (2 : ℕ) ^ 5 = 32 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 8 180 t,
      show ThreeGradeLadder.oddc 8 180 = 3 from by decide,
      show shortcutStep^[8] 180 = 20 from by decide,
      show (3 : ℕ) ^ 3 = 27 from by norm_num, hDt,
      show 20 + 27 * t = 1 + (27 * t + 19) from by ring]
  have hodd : P (2 ^ (v + 3) * (9 * w) - 1) ↔ P (3 ^ (v + 3) * (9 * w) - 1) := by
    have c1 := iter_label hp (v + 3) (2 ^ (v + 3) * (9 * w) - 1)
    rwa [odd_run (v + 3) (9 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 3 + 2) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 5 1619 (72 * t),
      show ThreeGradeLadder.oddc 5 1619 = 3 from by decide,
      show shortcutStep^[5] 1619 = 1367 from by decide,
      show (3 : ℕ) ^ 3 = 27 from by norm_num]
    have e3 : 2 ^ (v + 3) * (9 * w) = 72 * D := by rw [hD]; ring
    have key : 1367 + 27 * (72 * t) = 2 ^ (v + 3) * (9 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 3) * (9 * w) = 3 ^ (v + 3 + 2) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 4, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^4 n`, that is `B = 20 + 2^6 n`; write `3^5 n + 77 = 2^V w` with `V >= 11`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-11) w` with the
tower value `3^(V) w - 1`. Lower arm: 17 forced steps. Upper arm: 6 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j4_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 4 * n) (hx : 3 ^ 5 * n + 77 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 11 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 11) * w) ↔ P (3 ^ (V) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 11 := ⟨V - 11, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 243 * n + 77 = 2048 * D := by
    rw [hD]
    calc 243 * n + 77 = 3 ^ 5 * n + 77 := by norm_num
      _ = 2 ^ (v + 11) * w := hx
      _ = 2048 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 16 * n := by
    have e0 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 2048 * t + 1601 := ⟨n / 2048, by clear hB2 hD hw; omega⟩
  have hDt : D = 243 * t + 190 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 102484 + 2 ^ 17 * t := by
    have e1 : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 922355 + 2 ^ 6 * (18432 * t) := by
    have e1 : (2 : ℕ) ^ 17 = 131072 := by norm_num
    have e2 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 17 102484 t,
      show ThreeGradeLadder.oddc 17 102484 = 5 from by decide,
      show shortcutStep^[17] 102484 = 191 from by decide,
      show (3 : ℕ) ^ 5 = 243 from by norm_num, hDt,
      show 191 + 243 * t = 1 + (243 * t + 190) from by ring]
  have hodd : P (2 ^ (v + 11) * (w) - 1) ↔ P (3 ^ (v + 11) * (w) - 1) := by
    have c1 := iter_label hp (v + 11) (2 ^ (v + 11) * (w) - 1)
    rwa [odd_run (v + 11) (w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 11) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 6 922355 (18432 * t),
      show ThreeGradeLadder.oddc 6 922355 = 3 from by decide,
      show shortcutStep^[6] 922355 = 389119 from by decide,
      show (3 : ℕ) ^ 3 = 27 from by norm_num]
    have e3 : 2 ^ (v + 11) * (w) = 2048 * D := by rw [hD]; ring
    have key : 389119 + 27 * (18432 * t) = 2 ^ (v + 11) * (w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 11) * (w) = 3 ^ (v + 11) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 5, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^5 n`, that is `B = 20 + 2^7 n`; write `3^4 n + 13 = 2^V w` with `V >= 4`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-4) w` with the
tower value `3^(V + 1) w - 1`. Lower arm: 11 forced steps. Upper arm: 7 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j5_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 5 * n) (hx : 3 ^ 4 * n + 13 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 4 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 4) * w) ↔ P (3 ^ (V + 1) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 4 := ⟨V - 4, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 81 * n + 13 = 16 * D := by
    rw [hD]
    calc 81 * n + 13 = 3 ^ 4 * n + 13 := by norm_num
      _ = 2 ^ (v + 4) * w := hx
      _ = 16 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 32 * n := by
    have e0 : (2 : ℕ) ^ 5 = 32 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 16 * t + 3 := ⟨n / 16, by clear hB2 hD hw; omega⟩
  have hDt : D = 81 * t + 16 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 404 + 2 ^ 11 * t := by
    have e1 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 3635 + 2 ^ 7 * (144 * t) := by
    have e1 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    have e2 : (2 : ℕ) ^ 7 = 128 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 11 404 t,
      show ThreeGradeLadder.oddc 11 404 = 4 from by decide,
      show shortcutStep^[11] 404 = 17 from by decide,
      show (3 : ℕ) ^ 4 = 81 from by norm_num, hDt,
      show 17 + 81 * t = 1 + (81 * t + 16) from by ring]
  have hodd : P (2 ^ (v + 4) * (3 * w) - 1) ↔ P (3 ^ (v + 4) * (3 * w) - 1) := by
    have c1 := iter_label hp (v + 4) (2 ^ (v + 4) * (3 * w) - 1)
    rwa [odd_run (v + 4) (3 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 4 + 1) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 7 3635 (144 * t),
      show ThreeGradeLadder.oddc 7 3635 = 3 from by decide,
      show shortcutStep^[7] 3635 = 767 from by decide,
      show (3 : ℕ) ^ 3 = 27 from by norm_num]
    have e3 : 2 ^ (v + 4) * (3 * w) = 48 * D := by rw [hD]; ring
    have key : 767 + 27 * (144 * t) = 2 ^ (v + 4) * (3 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 4) * (3 * w) = 3 ^ (v + 4 + 1) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 6, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^6 n`, that is `B = 20 + 2^8 n`; write `3^4 n + 7 = 2^V w` with `V >= 4`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-4) w` with the
tower value `3^(V) w - 1`. Lower arm: 12 forced steps. Upper arm: 9 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j6_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 6 * n) (hx : 3 ^ 4 * n + 7 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 4 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 4) * w) ↔ P (3 ^ (V) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 4 := ⟨V - 4, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 81 * n + 7 = 16 * D := by
    rw [hD]
    calc 81 * n + 7 = 3 ^ 4 * n + 7 := by norm_num
      _ = 2 ^ (v + 4) * w := hx
      _ = 16 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 64 * n := by
    have e0 : (2 : ℕ) ^ 6 = 64 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 16 * t + 9 := ⟨n / 16, by clear hB2 hD hw; omega⟩
  have hDt : D = 81 * t + 46 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 2324 + 2 ^ 12 * t := by
    have e1 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 20915 + 2 ^ 9 * (72 * t) := by
    have e1 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    have e2 : (2 : ℕ) ^ 9 = 512 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 12 2324 t,
      show ThreeGradeLadder.oddc 12 2324 = 4 from by decide,
      show shortcutStep^[12] 2324 = 47 from by decide,
      show (3 : ℕ) ^ 4 = 81 from by norm_num, hDt,
      show 47 + 81 * t = 1 + (81 * t + 46) from by ring]
  have hodd : P (2 ^ (v + 3) * (3 * w) - 1) ↔ P (3 ^ (v + 3) * (3 * w) - 1) := by
    have c1 := iter_label hp (v + 3) (2 ^ (v + 3) * (3 * w) - 1)
    rwa [odd_run (v + 3) (3 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 4) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 9 20915 (72 * t),
      show ThreeGradeLadder.oddc 9 20915 = 3 from by decide,
      show shortcutStep^[9] 20915 = 1103 from by decide,
      show (3 : ℕ) ^ 3 = 27 from by norm_num]
    have e3 : 2 ^ (v + 3) * (3 * w) = 24 * D := by rw [hD]; ring
    have key : 1103 + 27 * (72 * t) = 2 ^ (v + 3) * (3 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 3) * (3 * w) = 3 ^ (v + 4) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 7, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^7 n`, that is `B = 20 + 2^9 n`; write `3^6 n + 31 = 2^V w` with `V >= 8`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-8) w` with the
tower value `3^(V - 1) w - 1`. Lower arm: 17 forced steps. Upper arm: 10 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j7_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 7 * n) (hx : 3 ^ 6 * n + 31 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 8 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 8) * w) ↔ P (3 ^ (V - 1) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 8 := ⟨V - 8, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [show v + 8 - 1 = v + 7 from by omega]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 729 * n + 31 = 256 * D := by
    rw [hD]
    calc 729 * n + 31 = 3 ^ 6 * n + 31 := by norm_num
      _ = 2 ^ (v + 8) * w := hx
      _ = 256 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 128 * n := by
    have e0 : (2 : ℕ) ^ 7 = 128 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 256 * t + 73 := ⟨n / 256, by clear hB2 hD hw; omega⟩
  have hDt : D = 729 * t + 208 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 37396 + 2 ^ 17 * t := by
    have e1 : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 336563 + 2 ^ 10 * (1152 * t) := by
    have e1 : (2 : ℕ) ^ 17 = 131072 := by norm_num
    have e2 : (2 : ℕ) ^ 10 = 1024 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 17 37396 t,
      show ThreeGradeLadder.oddc 17 37396 = 6 from by decide,
      show shortcutStep^[17] 37396 = 209 from by decide,
      show (3 : ℕ) ^ 6 = 729 from by norm_num, hDt,
      show 209 + 729 * t = 1 + (729 * t + 208) from by ring]
  have hodd : P (2 ^ (v + 7) * (w) - 1) ↔ P (3 ^ (v + 7) * (w) - 1) := by
    have c1 := iter_label hp (v + 7) (2 ^ (v + 7) * (w) - 1)
    rwa [odd_run (v + 7) (w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 7) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 10 336563 (1152 * t),
      show ThreeGradeLadder.oddc 10 336563 = 4 from by decide,
      show shortcutStep^[10] 336563 = 26623 from by decide,
      show (3 : ℕ) ^ 4 = 81 from by norm_num]
    have e3 : 2 ^ (v + 7) * (w) = 128 * D := by rw [hD]; ring
    have key : 26623 + 81 * (1152 * t) = 2 ^ (v + 7) * (w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 7) * (w) = 3 ^ (v + 7) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 8, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^8 n`, that is `B = 20 + 2^10 n`; write `3^5 n + 5 = 2^V w` with `V >= 5`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-5) w` with the
tower value `3^(V + 2) w - 1`. Lower arm: 15 forced steps. Upper arm: 10 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j8_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 8 * n) (hx : 3 ^ 5 * n + 5 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 5 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 5) * w) ↔ P (3 ^ (V + 2) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 5 := ⟨V - 5, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 243 * n + 5 = 32 * D := by
    rw [hD]
    calc 243 * n + 5 = 3 ^ 5 * n + 5 := by norm_num
      _ = 2 ^ (v + 5) * w := hx
      _ = 32 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 256 * n := by
    have e0 : (2 : ℕ) ^ 8 = 256 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 25 := ⟨n / 32, by clear hB2 hD hw; omega⟩
  have hDt : D = 243 * t + 190 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 25620 + 2 ^ 15 * t := by
    have e1 : (2 : ℕ) ^ 15 = 32768 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 230579 + 2 ^ 10 * (288 * t) := by
    have e1 : (2 : ℕ) ^ 15 = 32768 := by norm_num
    have e2 : (2 : ℕ) ^ 10 = 1024 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 15 25620 t,
      show ThreeGradeLadder.oddc 15 25620 = 5 from by decide,
      show shortcutStep^[15] 25620 = 191 from by decide,
      show (3 : ℕ) ^ 5 = 243 from by norm_num, hDt,
      show 191 + 243 * t = 1 + (243 * t + 190) from by ring]
  have hodd : P (2 ^ (v + 5) * (9 * w) - 1) ↔ P (3 ^ (v + 5) * (9 * w) - 1) := by
    have c1 := iter_label hp (v + 5) (2 ^ (v + 5) * (9 * w) - 1)
    rwa [odd_run (v + 5) (9 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 5 + 2) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 10 230579 (288 * t),
      show ThreeGradeLadder.oddc 10 230579 = 5 from by decide,
      show shortcutStep^[10] 230579 = 54719 from by decide,
      show (3 : ℕ) ^ 5 = 243 from by norm_num]
    have e3 : 2 ^ (v + 5) * (9 * w) = 288 * D := by rw [hD]; ring
    have key : 54719 + 243 * (288 * t) = 2 ^ (v + 5) * (9 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 5) * (9 * w) = 3 ^ (v + 5 + 2) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 9, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^9 n`, that is `B = 20 + 2^11 n`; write `3^7 n + 23 = 2^V w` with `V >= 7`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-7) w` with the
tower value `3^(V) w - 1`. Lower arm: 18 forced steps. Upper arm: 11 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j9_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 9 * n) (hx : 3 ^ 7 * n + 23 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 7 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 7) * w) ↔ P (3 ^ (V) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 7 := ⟨V - 7, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 2187 * n + 23 = 128 * D := by
    rw [hD]
    calc 2187 * n + 23 = 3 ^ 7 * n + 23 := by norm_num
      _ = 2 ^ (v + 7) * w := hx
      _ = 128 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 512 * n := by
    have e0 : (2 : ℕ) ^ 9 = 512 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 91 := ⟨n / 128, by clear hB2 hD hw; omega⟩
  have hDt : D = 2187 * t + 1555 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 186388 + 2 ^ 18 * t := by
    have e1 : (2 : ℕ) ^ 18 = 262144 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 1677491 + 2 ^ 11 * (1152 * t) := by
    have e1 : (2 : ℕ) ^ 18 = 262144 := by norm_num
    have e2 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 18 186388 t,
      show ThreeGradeLadder.oddc 18 186388 = 7 from by decide,
      show shortcutStep^[18] 186388 = 1556 from by decide,
      show (3 : ℕ) ^ 7 = 2187 from by norm_num, hDt,
      show 1556 + 2187 * t = 1 + (2187 * t + 1555) from by ring]
  have hodd : P (2 ^ (v + 7) * (w) - 1) ↔ P (3 ^ (v + 7) * (w) - 1) := by
    have c1 := iter_label hp (v + 7) (2 ^ (v + 7) * (w) - 1)
    rwa [odd_run (v + 7) (w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 7) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 11 1677491 (1152 * t),
      show ThreeGradeLadder.oddc 11 1677491 = 5 from by decide,
      show shortcutStep^[11] 1677491 = 199039 from by decide,
      show (3 : ℕ) ^ 5 = 243 from by norm_num]
    have e3 : 2 ^ (v + 7) * (w) = 128 * D := by rw [hD]; ring
    have key : 199039 + 243 * (1152 * t) = 2 ^ (v + 7) * (w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 7) * (w) = 3 ^ (v + 7) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 10, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^10 n`, that is `B = 20 + 2^12 n`; write `3^7 n + 13 = 2^V w` with `V >= 8`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-8) w` with the
tower value `3^(V - 1) w - 1`. Lower arm: 20 forced steps. Upper arm: 13 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j10_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 10 * n) (hx : 3 ^ 7 * n + 13 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 8 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 8) * w) ↔ P (3 ^ (V - 1) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 8 := ⟨V - 8, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [show v + 8 - 1 = v + 7 from by omega]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 2187 * n + 13 = 256 * D := by
    rw [hD]
    calc 2187 * n + 13 = 3 ^ 7 * n + 13 := by norm_num
      _ = 2 ^ (v + 8) * w := hx
      _ = 256 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 1024 * n := by
    have e0 : (2 : ℕ) ^ 10 = 1024 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 256 * t + 57 := ⟨n / 256, by clear hB2 hD hw; omega⟩
  have hDt : D = 2187 * t + 487 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 233492 + 2 ^ 20 * t := by
    have e1 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 2101427 + 2 ^ 13 * (1152 * t) := by
    have e1 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    have e2 : (2 : ℕ) ^ 13 = 8192 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 20 233492 t,
      show ThreeGradeLadder.oddc 20 233492 = 7 from by decide,
      show shortcutStep^[20] 233492 = 488 from by decide,
      show (3 : ℕ) ^ 7 = 2187 from by norm_num, hDt,
      show 488 + 2187 * t = 1 + (2187 * t + 487) from by ring]
  have hodd : P (2 ^ (v + 7) * (w) - 1) ↔ P (3 ^ (v + 7) * (w) - 1) := by
    have c1 := iter_label hp (v + 7) (2 ^ (v + 7) * (w) - 1)
    rwa [odd_run (v + 7) (w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 7) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 13 2101427 (1152 * t),
      show ThreeGradeLadder.oddc 13 2101427 = 5 from by decide,
      show shortcutStep^[13] 2101427 = 62335 from by decide,
      show (3 : ℕ) ^ 5 = 243 from by norm_num]
    have e3 : 2 ^ (v + 7) * (w) = 128 * D := by rw [hD]; ring
    have key : 62335 + 243 * (1152 * t) = 2 ^ (v + 7) * (w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 7) * (w) = 3 ^ (v + 7) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 11, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^11 n`, that is `B = 20 + 2^13 n`; write `3^8 n + 19 = 2^V w` with `V >= 6`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-6) w` with the
tower value `3^(V - 1) w - 1`. Lower arm: 19 forced steps. Upper arm: 14 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j11_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 11 * n) (hx : 3 ^ 8 * n + 19 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 6 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 6) * w) ↔ P (3 ^ (V - 1) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 6 := ⟨V - 6, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [show v + 6 - 1 = v + 5 from by omega]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 6561 * n + 19 = 64 * D := by
    rw [hD]
    calc 6561 * n + 19 = 3 ^ 8 * n + 19 := by norm_num
      _ = 2 ^ (v + 6) * w := hx
      _ = 64 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 2048 * n := by
    have e0 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 64 * t + 13 := ⟨n / 64, by clear hB2 hD hw; omega⟩
  have hDt : D = 6561 * t + 1333 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 106516 + 2 ^ 19 * t := by
    have e1 : (2 : ℕ) ^ 19 = 524288 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 958643 + 2 ^ 14 * (288 * t) := by
    have e1 : (2 : ℕ) ^ 19 = 524288 := by norm_num
    have e2 : (2 : ℕ) ^ 14 = 16384 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 19 106516 t,
      show ThreeGradeLadder.oddc 19 106516 = 8 from by decide,
      show shortcutStep^[19] 106516 = 1334 from by decide,
      show (3 : ℕ) ^ 8 = 6561 from by norm_num, hDt,
      show 1334 + 6561 * t = 1 + (6561 * t + 1333) from by ring]
  have hodd : P (2 ^ (v + 5) * (w) - 1) ↔ P (3 ^ (v + 5) * (w) - 1) := by
    have c1 := iter_label hp (v + 5) (2 ^ (v + 5) * (w) - 1)
    rwa [odd_run (v + 5) (w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 5) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 14 958643 (288 * t),
      show ThreeGradeLadder.oddc 14 958643 = 6 from by decide,
      show shortcutStep^[14] 958643 = 42655 from by decide,
      show (3 : ℕ) ^ 6 = 729 from by norm_num]
    have e3 : 2 ^ (v + 5) * (w) = 32 * D := by rw [hD]; ring
    have key : 42655 + 729 * (288 * t) = 2 ^ (v + 5) * (w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 5) * (w) = 3 ^ (v + 5) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 12, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^12 n`, that is `B = 20 + 2^14 n`; write `3^6 n + 1 = 2^V w` with `V >= 2`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-2) w` with the
tower value `3^(V + 3) w - 1`. Lower arm: 16 forced steps. Upper arm: 14 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j12_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 12 * n) (hx : 3 ^ 6 * n + 1 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 2 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 2) * w) ↔ P (3 ^ (V + 3) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 2 := ⟨V - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 729 * n + 1 = 4 * D := by
    rw [hD]
    calc 729 * n + 1 = 3 ^ 6 * n + 1 := by norm_num
      _ = 2 ^ (v + 2) * w := hx
      _ = 4 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 4096 * n := by
    have e0 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 3 := ⟨n / 4, by clear hB2 hD hw; omega⟩
  have hDt : D = 729 * t + 547 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 49172 + 2 ^ 16 * t := by
    have e1 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 442547 + 2 ^ 14 * (36 * t) := by
    have e1 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    have e2 : (2 : ℕ) ^ 14 = 16384 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 16 49172 t,
      show ThreeGradeLadder.oddc 16 49172 = 6 from by decide,
      show shortcutStep^[16] 49172 = 548 from by decide,
      show (3 : ℕ) ^ 6 = 729 from by norm_num, hDt,
      show 548 + 729 * t = 1 + (729 * t + 547) from by ring]
  have hodd : P (2 ^ (v + 2) * (27 * w) - 1) ↔ P (3 ^ (v + 2) * (27 * w) - 1) := by
    have c1 := iter_label hp (v + 2) (2 ^ (v + 2) * (27 * w) - 1)
    rwa [odd_run (v + 2) (27 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 2 + 3) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 14 442547 (36 * t),
      show ThreeGradeLadder.oddc 14 442547 = 7 from by decide,
      show shortcutStep^[14] 442547 = 59075 from by decide,
      show (3 : ℕ) ^ 7 = 2187 from by norm_num]
    have e3 : 2 ^ (v + 2) * (27 * w) = 108 * D := by rw [hD]; ring
    have key : 59075 + 2187 * (36 * t) = 2 ^ (v + 2) * (27 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 2) * (27 * w) = 3 ^ (v + 2 + 3) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 13, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^13 n`, that is `B = 20 + 2^15 n`; write `3^8 n + 5 = 2^V w` with `V >= 5`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-5) w` with the
tower value `3^(V) w - 1`. Lower arm: 20 forced steps. Upper arm: 16 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j13_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 13 * n) (hx : 3 ^ 8 * n + 5 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 5 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 5) * w) ↔ P (3 ^ (V) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 5 := ⟨V - 5, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 6561 * n + 5 = 32 * D := by
    rw [hD]
    calc 6561 * n + 5 = 3 ^ 8 * n + 5 := by norm_num
      _ = 2 ^ (v + 5) * w := hx
      _ = 32 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 8192 * n := by
    have e0 : (2 : ℕ) ^ 13 = 8192 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 32 * t + 27 := ⟨n / 32, by clear hB2 hD hw; omega⟩
  have hDt : D = 6561 * t + 5536 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 884756 + 2 ^ 20 * t := by
    have e1 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 7962803 + 2 ^ 16 * (144 * t) := by
    have e1 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    have e2 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 20 884756 t,
      show ThreeGradeLadder.oddc 20 884756 = 8 from by decide,
      show shortcutStep^[20] 884756 = 5537 from by decide,
      show (3 : ℕ) ^ 8 = 6561 from by norm_num, hDt,
      show 5537 + 6561 * t = 1 + (6561 * t + 5536) from by ring]
  have hodd : P (2 ^ (v + 4) * (3 * w) - 1) ↔ P (3 ^ (v + 4) * (3 * w) - 1) := by
    have c1 := iter_label hp (v + 4) (2 ^ (v + 4) * (3 * w) - 1)
    rwa [odd_run (v + 4) (3 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 5) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 16 7962803 (144 * t),
      show ThreeGradeLadder.oddc 16 7962803 = 7 from by decide,
      show shortcutStep^[16] 7962803 = 265727 from by decide,
      show (3 : ℕ) ^ 7 = 2187 from by norm_num]
    have e3 : 2 ^ (v + 4) * (3 * w) = 48 * D := by rw [hD]; ring
    have key : 265727 + 2187 * (144 * t) = 2 ^ (v + 4) * (3 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 4) * (3 * w) = 3 ^ (v + 5) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 14, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^14 n`, that is `B = 20 + 2^16 n`; write `3^9 n + 7 = 2^V w` with `V >= 10`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 9 2^(V-10) w` with the
tower value `3^(V + 1) w - 1`. Lower arm: 26 forced steps. Upper arm: 16 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j14_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 14 * n) (hx : 3 ^ 9 * n + 7 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 10 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 9 * 2 ^ (V - 10) * w) ↔ P (3 ^ (V + 1) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 10 := ⟨V - 10, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [show 1 + 9 * 2 ^ v * w = 1 + 9 * (2 ^ v * w) from by ring]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 19683 * n + 7 = 1024 * D := by
    rw [hD]
    calc 19683 * n + 7 = 3 ^ 9 * n + 7 := by norm_num
      _ = 2 ^ (v + 10) * w := hx
      _ = 1024 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 16384 * n := by
    have e0 : (2 : ℕ) ^ 14 = 16384 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 1024 * t + 627 := ⟨n / 1024, by clear hB2 hD hw; omega⟩
  have hDt : D = 19683 * t + 12052 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 41091092 + 2 ^ 26 * t := by
    have e1 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 369819827 + 2 ^ 16 * (9216 * t) := by
    have e1 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    have e2 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + 9 * D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 26 41091092 t,
      show ThreeGradeLadder.oddc 26 41091092 = 11 from by decide,
      show shortcutStep^[26] 41091092 = 108469 from by decide,
      show (3 : ℕ) ^ 11 = 177147 from by norm_num, hDt,
      show 108469 + 177147 * t = 1 + 9 * (19683 * t + 12052) from by ring]
  have hodd : P (2 ^ (v + 10) * (3 * w) - 1) ↔ P (3 ^ (v + 10) * (3 * w) - 1) := by
    have c1 := iter_label hp (v + 10) (2 ^ (v + 10) * (3 * w) - 1)
    rwa [odd_run (v + 10) (3 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 10 + 1) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 16 369819827 (9216 * t),
      show ThreeGradeLadder.oddc 16 369819827 = 8 from by decide,
      show shortcutStep^[16] 369819827 = 37023743 from by decide,
      show (3 : ℕ) ^ 8 = 6561 from by norm_num]
    have e3 : 2 ^ (v + 10) * (3 * w) = 3072 * D := by rw [hD]; ring
    have key : 37023743 + 6561 * (9216 * t) = 2 ^ (v + 10) * (3 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 10) * (3 * w) = 3 ^ (v + 10 + 1) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 15, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^15 n`, that is `B = 20 + 2^17 n`; write `3^10 n + 11 = 2^V w` with `V >= 7`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-7) w` with the
tower value `3^(V) w - 1`. Lower arm: 24 forced steps. Upper arm: 17 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j15_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 15 * n) (hx : 3 ^ 10 * n + 11 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 7 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 7) * w) ↔ P (3 ^ (V) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 7 := ⟨V - 7, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 59049 * n + 11 = 128 * D := by
    rw [hD]
    calc 59049 * n + 11 = 3 ^ 10 * n + 11 := by norm_num
      _ = 2 ^ (v + 7) * w := hx
      _ = 128 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 32768 * n := by
    have e0 : (2 : ℕ) ^ 15 = 32768 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 109 := ⟨n / 128, by clear hB2 hD hw; omega⟩
  have hDt : D = 59049 * t + 50284 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 14286868 + 2 ^ 24 * t := by
    have e1 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 128581811 + 2 ^ 17 * (1152 * t) := by
    have e1 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
    have e2 : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 24 14286868 t,
      show ThreeGradeLadder.oddc 24 14286868 = 10 from by decide,
      show shortcutStep^[24] 14286868 = 50285 from by decide,
      show (3 : ℕ) ^ 10 = 59049 from by norm_num, hDt,
      show 50285 + 59049 * t = 1 + (59049 * t + 50284) from by ring]
  have hodd : P (2 ^ (v + 7) * (w) - 1) ↔ P (3 ^ (v + 7) * (w) - 1) := by
    have c1 := iter_label hp (v + 7) (2 ^ (v + 7) * (w) - 1)
    rwa [odd_run (v + 7) (w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 7) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 17 128581811 (1152 * t),
      show ThreeGradeLadder.oddc 17 128581811 = 8 from by decide,
      show shortcutStep^[17] 128581811 = 6436351 from by decide,
      show (3 : ℕ) ^ 8 = 6561 from by norm_num]
    have e3 : 2 ^ (v + 7) * (w) = 128 * D := by rw [hD]; ring
    have key : 6436351 + 6561 * (1152 * t) = 2 ^ (v + 7) * (w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 7) * (w) = 3 ^ (v + 7) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 16, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^16 n`, that is `B = 20 + 2^18 n`; write `3^10 n + 7 = 2^V w` with `V >= 10`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 9 2^(V-10) w` with the
tower value `3^(V - 1) w - 1`. Lower arm: 28 forced steps. Upper arm: 19 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j16_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 16 * n) (hx : 3 ^ 10 * n + 7 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 10 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 9 * 2 ^ (V - 10) * w) ↔ P (3 ^ (V - 1) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 10 := ⟨V - 10, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [show 1 + 9 * 2 ^ v * w = 1 + 9 * (2 ^ v * w) from by ring]
  rw [show v + 10 - 1 = v + 9 from by omega]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 59049 * n + 7 = 1024 * D := by
    rw [hD]
    calc 59049 * n + 7 = 3 ^ 10 * n + 7 := by norm_num
      _ = 2 ^ (v + 10) * w := hx
      _ = 1024 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 65536 * n := by
    have e0 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 1024 * t + 209 := ⟨n / 1024, by clear hB2 hD hw; omega⟩
  have hDt : D = 59049 * t + 12052 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 54788116 + 2 ^ 28 * t := by
    have e1 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 493093043 + 2 ^ 19 * (4608 * t) := by
    have e1 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
    have e2 : (2 : ℕ) ^ 19 = 524288 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + 9 * D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 28 54788116 t,
      show ThreeGradeLadder.oddc 28 54788116 = 12 from by decide,
      show shortcutStep^[28] 54788116 = 108469 from by decide,
      show (3 : ℕ) ^ 12 = 531441 from by norm_num, hDt,
      show 108469 + 531441 * t = 1 + 9 * (59049 * t + 12052) from by ring]
  have hodd : P (2 ^ (v + 9) * (w) - 1) ↔ P (3 ^ (v + 9) * (w) - 1) := by
    have c1 := iter_label hp (v + 9) (2 ^ (v + 9) * (w) - 1)
    rwa [odd_run (v + 9) (w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 9) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 19 493093043 (4608 * t),
      show ThreeGradeLadder.oddc 19 493093043 = 8 from by decide,
      show shortcutStep^[19] 493093043 = 6170623 from by decide,
      show (3 : ℕ) ^ 8 = 6561 from by norm_num]
    have e3 : 2 ^ (v + 9) * (w) = 512 * D := by rw [hD]; ring
    have key : 6170623 + 6561 * (4608 * t) = 2 ^ (v + 9) * (w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 9) * (w) = 3 ^ (v + 9) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 17, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^17 n`, that is `B = 20 + 2^19 n`; write `3^9 n + 1 = 2^V w` with `V >= 6`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 9 2^(V-6) w` with the
tower value `3^(V + 2) w - 1`. Lower arm: 25 forced steps. Upper arm: 19 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j17_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 17 * n) (hx : 3 ^ 9 * n + 1 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 6 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 9 * 2 ^ (V - 6) * w) ↔ P (3 ^ (V + 2) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 6 := ⟨V - 6, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [show 1 + 9 * 2 ^ v * w = 1 + 9 * (2 ^ v * w) from by ring]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 19683 * n + 1 = 64 * D := by
    rw [hD]
    calc 19683 * n + 1 = 3 ^ 9 * n + 1 := by norm_num
      _ = 2 ^ (v + 6) * w := hx
      _ = 64 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 131072 * n := by
    have e0 : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 64 * t + 53 := ⟨n / 64, by clear hB2 hD hw; omega⟩
  have hDt : D = 19683 * t + 16300 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 27787284 + 2 ^ 25 * t := by
    have e1 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 250085555 + 2 ^ 19 * (576 * t) := by
    have e1 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    have e2 : (2 : ℕ) ^ 19 = 524288 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + 9 * D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 25 27787284 t,
      show ThreeGradeLadder.oddc 25 27787284 = 11 from by decide,
      show shortcutStep^[25] 27787284 = 146701 from by decide,
      show (3 : ℕ) ^ 11 = 177147 from by norm_num, hDt,
      show 146701 + 177147 * t = 1 + 9 * (19683 * t + 16300) from by ring]
  have hodd : P (2 ^ (v + 6) * (9 * w) - 1) ↔ P (3 ^ (v + 6) * (9 * w) - 1) := by
    have c1 := iter_label hp (v + 6) (2 ^ (v + 6) * (9 * w) - 1)
    rwa [odd_run (v + 6) (9 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 6 + 2) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 19 250085555 (576 * t),
      show ThreeGradeLadder.oddc 19 250085555 = 9 from by decide,
      show shortcutStep^[19] 250085555 = 9388799 from by decide,
      show (3 : ℕ) ^ 9 = 19683 from by norm_num]
    have e3 : 2 ^ (v + 6) * (9 * w) = 576 * D := by rw [hD]; ring
    have key : 9388799 + 19683 * (576 * t) = 2 ^ (v + 6) * (9 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 6) * (9 * w) = 3 ^ (v + 6 + 2) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 18, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^18 n`, that is `B = 20 + 2^20 n`; write `3^11 n + 5 = 2^V w` with `V >= 7`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 2^(V-7) w` with the
tower value `3^(V) w - 1`. Lower arm: 27 forced steps. Upper arm: 20 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j18_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 18 * n) (hx : 3 ^ 11 * n + 5 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 7 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 7) * w) ↔ P (3 ^ (V) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 7 := ⟨V - 7, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 177147 * n + 5 = 128 * D := by
    rw [hD]
    calc 177147 * n + 5 = 3 ^ 11 * n + 5 := by norm_num
      _ = 2 ^ (v + 7) * w := hx
      _ = 128 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 262144 * n := by
    have e0 : (2 : ℕ) ^ 18 = 262144 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 128 * t + 1 := ⟨n / 128, by clear hB2 hD hw; omega⟩
  have hDt : D = 177147 * t + 1384 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 1048596 + 2 ^ 27 * t := by
    have e1 : (2 : ℕ) ^ 27 = 134217728 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 9437363 + 2 ^ 20 * (1152 * t) := by
    have e1 : (2 : ℕ) ^ 27 = 134217728 := by norm_num
    have e2 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 27 1048596 t,
      show ThreeGradeLadder.oddc 27 1048596 = 11 from by decide,
      show shortcutStep^[27] 1048596 = 1385 from by decide,
      show (3 : ℕ) ^ 11 = 177147 from by norm_num, hDt,
      show 1385 + 177147 * t = 1 + (177147 * t + 1384) from by ring]
  have hodd : P (2 ^ (v + 7) * (w) - 1) ↔ P (3 ^ (v + 7) * (w) - 1) := by
    have c1 := iter_label hp (v + 7) (2 ^ (v + 7) * (w) - 1)
    rwa [odd_run (v + 7) (w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 7) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 20 9437363 (1152 * t),
      show ThreeGradeLadder.oddc 20 9437363 = 9 from by decide,
      show shortcutStep^[20] 9437363 = 177151 from by decide,
      show (3 : ℕ) ^ 9 = 19683 from by norm_num]
    have e3 : 2 ^ (v + 7) * (w) = 128 * D := by rw [hD]; ring
    have key : 177151 + 19683 * (1152 * t) = 2 ^ (v + 7) * (w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 7) * (w) = 3 ^ (v + 7) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 19, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^19 n`, that is `B = 20 + 2^21 n`; write `3^10 n + 1 = 2^V w` with `V >= 6`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 9 2^(V-6) w` with the
tower value `3^(V + 1) w - 1`. Lower arm: 27 forced steps. Upper arm: 21 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j19_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 19 * n) (hx : 3 ^ 10 * n + 1 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 6 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 9 * 2 ^ (V - 6) * w) ↔ P (3 ^ (V + 1) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 6 := ⟨V - 6, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [show 1 + 9 * 2 ^ v * w = 1 + 9 * (2 ^ v * w) from by ring]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 59049 * n + 1 = 64 * D := by
    rw [hD]
    calc 59049 * n + 1 = 3 ^ 10 * n + 1 := by norm_num
      _ = 2 ^ (v + 6) * w := hx
      _ = 64 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 524288 * n := by
    have e0 : (2 : ℕ) ^ 19 = 524288 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 64 * t + 39 := ⟨n / 64, by clear hB2 hD hw; omega⟩
  have hDt : D = 59049 * t + 35983 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 81788948 + 2 ^ 27 * t := by
    have e1 : (2 : ℕ) ^ 27 = 134217728 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 736100531 + 2 ^ 21 * (576 * t) := by
    have e1 : (2 : ℕ) ^ 27 = 134217728 := by norm_num
    have e2 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + 9 * D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 27 81788948 t,
      show ThreeGradeLadder.oddc 27 81788948 = 12 from by decide,
      show shortcutStep^[27] 81788948 = 323848 from by decide,
      show (3 : ℕ) ^ 12 = 531441 from by norm_num, hDt,
      show 323848 + 531441 * t = 1 + 9 * (59049 * t + 35983) from by ring]
  have hodd : P (2 ^ (v + 6) * (3 * w) - 1) ↔ P (3 ^ (v + 6) * (3 * w) - 1) := by
    have c1 := iter_label hp (v + 6) (2 ^ (v + 6) * (3 * w) - 1)
    rwa [odd_run (v + 6) (3 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 6 + 1) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 21 736100531 (576 * t),
      show ThreeGradeLadder.oddc 21 736100531 = 9 from by decide,
      show shortcutStep^[21] 736100531 = 6908735 from by decide,
      show (3 : ℕ) ^ 9 = 19683 from by norm_num]
    have e3 : 2 ^ (v + 6) * (3 * w) = 192 * D := by rw [hD]; ring
    have key : 6908735 + 19683 * (576 * t) = 2 ^ (v + 6) * (3 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 6) * (3 * w) = 3 ^ (v + 6 + 1) * w from by ring]
  exact iff_congr L U

/-- **Row 224, own height j = 21, shell normal form.** The parent is `B = 244 + 288 k` with
`56 + 72 k = 2^21 n`, that is `B = 20 + 2^23 n`; write `3^11 n + 1 = 2^V w` with `V >= 6`.
The callback at `B` is exactly the comparison of the dyadic value `1 + 9 2^(V-6) w` with the
tower value `3^(V + 1) w - 1`. Lower arm: 29 forced steps. Upper arm: 23 forced steps and then the
escalator. Forced steps only, no rank and no agreement hypothesis. -/
theorem q224_j21_shell_form {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 21 * n) (hx : 3 ^ 11 * n + 1 = 2 ^ V * w)
    (hw : w % 2 = 1) (hV : 6 ≤ V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔
      (P (1 + 9 * 2 ^ (V - 6) * w) ↔ P (3 ^ (V + 1) * w - 1)) := by
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 6 := ⟨V - 6, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [show 1 + 9 * 2 ^ v * w = 1 + 9 * (2 ^ v * w) from by ring]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  rw [← hD]
  have hxD : 177147 * n + 1 = 64 * D := by
    rw [hD]
    calc 177147 * n + 1 = 3 ^ 11 * n + 1 := by norm_num
      _ = 2 ^ (v + 6) * w := hx
      _ = 64 * (2 ^ v * w) := by ring
  have hB2 : 56 + 72 * k = 2097152 * n := by
    have e0 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
    rw [e0] at hB; exact hB
  clear hx hB hV
  obtain ⟨t, rfl⟩ : ∃ t, n = 64 * t + 13 := ⟨n / 64, by clear hB2 hD hw; omega⟩
  have hDt : D = 177147 * t + 35983 := by clear hB2 hD; omega
  have hbl : 244 + 288 * k = 109051924 + 2 ^ 29 * t := by
    have e1 : (2 : ℕ) ^ 29 = 536870912 := by norm_num
    rw [e1]; clear hxD hDt hD; omega
  have hbu : 9 * (244 + 288 * k) - 1 = 981467315 + 2 ^ 23 * (576 * t) := by
    have e1 : (2 : ℕ) ^ 29 = 536870912 := by norm_num
    have e2 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    rw [hbl, e1, e2]; clear hxD hDt hD hbl hB2; omega
  clear hxD hB2
  have L : P (244 + 288 * k) ↔ P (1 + 9 * D) := by
    rw [hbl, ThreeGradeLadder.affine_run hp 29 109051924 t,
      show ThreeGradeLadder.oddc 29 109051924 = 13 from by decide,
      show shortcutStep^[29] 109051924 = 323848 from by decide,
      show (3 : ℕ) ^ 13 = 1594323 from by norm_num, hDt,
      show 323848 + 1594323 * t = 1 + 9 * (177147 * t + 35983) from by ring]
  have hodd : P (2 ^ (v + 6) * (3 * w) - 1) ↔ P (3 ^ (v + 6) * (3 * w) - 1) := by
    have c1 := iter_label hp (v + 6) (2 ^ (v + 6) * (3 * w) - 1)
    rwa [odd_run (v + 6) (3 * w) (by omega)] at c1
  have U : P (9 * (244 + 288 * k) - 1) ↔ P (3 ^ (v + 6 + 1) * w - 1) := by
    rw [hbu, ThreeGradeLadder.affine_run hp 23 981467315 (576 * t),
      show ThreeGradeLadder.oddc 23 981467315 = 10 from by decide,
      show shortcutStep^[23] 981467315 = 6908735 from by decide,
      show (3 : ℕ) ^ 10 = 59049 from by norm_num]
    have e3 : 2 ^ (v + 6) * (3 * w) = 192 * D := by rw [hD]; ring
    have key : 6908735 + 59049 * (576 * t) = 2 ^ (v + 6) * (3 * w) - 1 := by
      rw [e3, hDt]
      exact Nat.eq_sub_of_add_eq (by ring)
    rw [key, hodd,
      show (3 : ℕ) ^ (v + 6) * (3 * w) = 3 ^ (v + 6 + 1) * w from by ring]
  exact iff_congr L U

end CollatzConjecture.ThreeRow224ShellForm
