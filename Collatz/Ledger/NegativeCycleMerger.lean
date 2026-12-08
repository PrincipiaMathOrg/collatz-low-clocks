import Collatz.Ledger.MixedResiduesMore

/-! # A late smaller-start merger from the negative orbit of minus seventeen -/

namespace CollatzConjecture

open Function

private theorem minusSeventeenPrefix {i A b u : ℕ} (hu : 0 < u) (hi : 17 ≤ 2 ^ i)
    (hb : b ≤ 3 ^ A) (hbase : shortcutStep^[i] (2 ^ i - 17) = 3 ^ A - b)
    (hs : shortcutSlope i (2 ^ i - 17) = 3 ^ A) :
    shortcutStep^[i] (2 ^ i * u - 17) = 3 ^ A * u - b := by
  have hc : u - 1 + 1 = u := Nat.sub_add_cancel hu
  have hx := congrArg (fun n : ℕ => 2 ^ i * n) hc
  have hy := congrArg (fun n : ℕ => 3 ^ A * n) hc
  simp only [Nat.mul_add, Nat.mul_one] at hx hy
  rw [show 2 ^ i * u - 17 = 2 ^ i - 17 + 2 ^ i * (u - 1) by omega,
    shortcutIterate_add_pow, hbase, hs]
  omega

private theorem minusSeventeenFullBlock {v : ℕ} (hv : 0 < v) :
    shortcutStep^[11] (2048 * v - 17) = 2187 * v - 17 :=
  minusSeventeenPrefix (i := 11) (A := 7) hv (by decide) (by decide) (by decide) (by decide)

/-- Eleven shortcut steps from the indicated residue apply the affine block
with the same coefficients as the negative cycle through minus seventeen. -/
theorem shortcutIterate_minusSeventeenBlocks (k v : ℕ) (hv : 0 < v) :
    shortcutStep^[11 * k] (2048 ^ k * v - 17) = 2187 ^ k * v - 17 := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [show 11 * (k + 1) = 11 * k + 11 by ring, iterate_add_apply]
    rw [show 2048 ^ (k + 1) * v = 2048 * (2048 ^ k * v) by rw [pow_succ]; ring]
    rw [minusSeventeenFullBlock (by positivity : 0 < 2048 ^ k * v)]
    rw [show 2187 * (2048 ^ k * v) = 2048 ^ k * (2187 * v) by ring, ih _ (by positivity)]
    rw [pow_succ, mul_assoc]

private theorem minusSeventeenPhase {r : ℕ} :
    (729 * 2187 ^ (256 * r + 116)) % 1024 = 969 := by
  have hperiod : Nat.ModEq 1024 (3 ^ 256) 1 := by decide
  have hrem : Nat.ModEq 1024 (3 ^ 50) 969 := by decide
  have h := (hperiod.pow (7 * r + 3)).mul hrem
  have hp : 729 * 2187 ^ (256 * r + 116) = 3 ^ (256 * (7 * r + 3) + 50) := by
    rw [show 256 * (7 * r + 3) + 50 = 6 + 7 * (256 * r + 116) by omega,
      pow_add (3 : ℕ) 6 (7 * (256 * r + 116)), pow_mul (3 : ℕ) 7 (256 * r + 116)]
    rfl
  rw [hp, pow_add, pow_mul]
  simpa [Nat.ModEq] using h

/-- The two-gap change at the last two odd inputs gives exact shortcut merger
clocks for every block count and cofactor in the terminal dyadic residue. -/
theorem minusSeventeen_switch {k u : ℕ} (hu : 0 < u)
    (hmod : (243 * (2187 ^ k * u)) % 1024 = 969) :
    let m := 2048 ^ k * (128 * u) - 17
    let n := 2048 ^ k * (2048 * u) - 17
    shortcutStep^[20 + 11 * k] n = shortcutStep^[16 + 11 * k] m ∧
      shortcutStep^[19 + 11 * k] n ≠ shortcutStep^[15 + 11 * k] m := by
  let w := 2187 ^ k * u
  let v := 243 * w
  let q := v / 1024
  have hv : v = 1024 * q + 969 := by
    change v % 1024 = 969 at hmod
    dsimp only [q]
    omega
  have hn₇ : shortcutStep^[7] (2187 ^ k * (2048 * u) - 17) = 48 * v - 91 := by
    rw [show 2187 ^ k * (2048 * u) = 2 ^ 7 * (16 * w) by dsimp only [w]; norm_num; ring]
    rw [minusSeventeenPrefix (A := 6) (b := 91) (by dsimp only [w]; positivity)
      (by decide) (by decide) (by decide) (by decide)]
    dsimp only [v]
    congr 1
    norm_num
    ring
  have hm₆ : shortcutStep^[6] (2187 ^ k * (128 * u) - 17) = 2 * v - 61 := by
    rw [show 2187 ^ k * (128 * u) = 2 ^ 6 * (2 * w) by dsimp only [w]; norm_num; ring]
    rw [minusSeventeenPrefix (A := 5) (b := 61) (by dsimp only [w]; positivity)
      (by decide) (by decide) (by decide) (by decide)]
    dsimp only [v]
    congr 1
    norm_num
    ring
  have hnshape : 48 * v - 91 = 46421 + 2 ^ 13 * (6 * q) := by norm_num; omega
  have hmshape : 2 * v - 61 = 1877 + 2 ^ 10 * (2 * q) := by norm_num; omega
  have hn₁₃ : shortcutStep^[13] (48 * v - 91) = 17 + 18 * q := by
    rw [hnshape, shortcutIterate_add_pow, show shortcutStep^[13] 46421 = 17 by decide,
      show shortcutSlope 13 46421 = 3 by decide]
    omega
  have hm₁₀ : shortcutStep^[10] (2 * v - 61) = 17 + 18 * q := by
    rw [hmshape, shortcutIterate_add_pow, show shortcutStep^[10] 1877 = 17 by decide,
      show shortcutSlope 10 1877 = 9 by decide]
    omega
  have hn₁₂ : shortcutStep^[12] (48 * v - 91) = 34 + 36 * q := by
    rw [hnshape, show 2 ^ 13 * (6 * q) = 2 ^ 12 * (12 * q) by norm_num; ring,
      shortcutIterate_add_pow, show shortcutStep^[12] 46421 = 34 by decide,
      show shortcutSlope 12 46421 = 3 by decide]
    omega
  have hm₉ : shortcutStep^[9] (2 * v - 61) = 11 + 12 * q := by
    rw [hmshape, show 2 ^ 10 * (2 * q) = 2 ^ 9 * (4 * q) by norm_num; ring,
      shortcutIterate_add_pow, show shortcutStep^[9] 1877 = 11 by decide,
      show shortcutSlope 9 1877 = 3 by decide]
    omega
  dsimp only
  constructor
  · rw [iterate_add_apply, iterate_add_apply,
      shortcutIterate_minusSeventeenBlocks k (2048 * u) (by positivity),
      shortcutIterate_minusSeventeenBlocks k (128 * u) (by positivity), show 20 = 13 + 7 by decide,
      show 16 = 10 + 6 by decide, iterate_add_apply, iterate_add_apply, hn₇, hm₆, hn₁₃, hm₁₀]
  · rw [iterate_add_apply, iterate_add_apply,
      shortcutIterate_minusSeventeenBlocks k (2048 * u) (by positivity),
      shortcutIterate_minusSeventeenBlocks k (128 * u) (by positivity), show 19 = 12 + 7 by decide,
      show 15 = 9 + 6 by decide, iterate_add_apply, iterate_add_apply, hn₇, hm₆, hn₁₂, hm₉]
    omega

set_option maxRecDepth 4096 in
/-- Fixing the cofactor gives an infinite family of unit-preserving mergers
strictly beyond the parity replay window of the original start. -/
theorem minusSeventeen_lateUnitMerger (r : ℕ) :
    let k := 256 * r + 116
    let m := 2048 ^ k * 384 - 17
    let n := 2048 ^ k * 6144 - 17
    0 < m ∧ m < n ∧ m % 3 = 1 ∧ n % 3 = 1 ∧ n < 2 ^ (20 + 11 * k) ∧
      shortcutStep^[20 + 11 * k] n = shortcutStep^[16 + 11 * k] m ∧
      shortcutStep^[19 + 11 * k] n ≠ shortcutStep^[15 + 11 * k] m := by
  let k := 256 * r + 116
  have hv : (243 * (2187 ^ k * 3)) % 1024 = 969 := by
    rw [show 243 * (2187 ^ k * 3) = 729 * 2187 ^ k by ring]
    exact minusSeventeenPhase
  have bounds (a : ℕ) (ha : 0 < a) :
      0 < a * 384 - 17 ∧ a * 384 - 17 < a * 6144 - 17 ∧ (a * 384 - 17) % 3 = 1 ∧
        (a * 6144 - 17) % 3 = 1 ∧ a * 6144 - 17 < 1048576 * a := by
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨hpos, hlt, hm, hn, ht⟩ := bounds (2048 ^ k) (by positivity)
  have hclock : 2 ^ (20 + 11 * k) = 1048576 * 2048 ^ k := by rw [pow_add, pow_mul]; rfl
  have hlate : 2048 ^ k * 6144 - 17 < 2 ^ (20 + 11 * k) := by rwa [hclock]
  have hpaths := minusSeventeen_switch (k := k) (u := 3) (by decide) hv
  exact ⟨hpos, hlt, hm, hn, hlate, hpaths⟩

end CollatzConjecture
