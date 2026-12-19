import Mathlib

/-!
# Direct-meeting pair walk (k, m): transitions, entry, head state

lean-g, 2026-12-16, lean-345eb687e426.

Integer form of thinking-b n-6e1bb3e76e sec.1-2.  Arms `x = T^t B`,
`y = T^t Y` (`B = 82 + 576u`, `Y = 9B - 1`, shortcut `T`), odd-count
difference `k = a - b`.  With `n = |k - 2|` the state coordinate is
`mHigh n x y = 3^n * y - x` for `k = 2 + n` and
`mLow n x y = y - 3^n * x` for `k = 2 - n` (both `y - x` at `k = 2`),
avoiding rational `E_t`.  Arm parities agree iff `m` is even; the four
transition cases in `2 * m'` integer form; meeting at `k = 2` iff
`m = 0` iff `y = x`; predecessors of `(2, 0)` other than itself are
exactly `(3, -1)` with `p = 0` and `(1, 1)` with `p = 1`; head state
at `t = 6` is `(0, -28)` with parity words `p = 010111`, `q = 101011`.

Scope: transition algebra and head computation only.  No density,
hitting-probability, spurious-meeting, Source/Remaining, Q(B) cover,
S cover, callbacks, or ChartAsk claim.
-/

namespace CollatzConjecture.PairWalk

/-- State coordinate for `k = 2 + n`: `m = 3^n * y - x`. -/
def mHigh (n : ℕ) (x y : ℤ) : ℤ := 3 ^ n * y - x

/-- State coordinate for `k = 2 - n`: `m = y - 3^n * x`. -/
def mLow (n : ℕ) (x y : ℤ) : ℤ := y - 3 ^ n * x

theorem mHigh_zero (x y : ℤ) : mHigh 0 x y = y - x := by
  unfold mHigh; ring

theorem mLow_zero (x y : ℤ) : mLow 0 x y = y - x := by
  unfold mLow; ring

/-- Meeting at `k = 2`: `m = 0` iff the arms are equal. -/
theorem mHigh_zero_eq_zero_iff (x y : ℤ) :
    mHigh 0 x y = 0 ↔ y = x := by
  rw [mHigh_zero]; constructor <;> intro h <;> linarith

theorem even_mHigh_iff (n : ℕ) (x y : ℤ) :
    Even (mHigh n x y) ↔ Even (y - x) := by
  have hodd : Odd (3 ^ n : ℤ) := Odd.pow ⟨1, rfl⟩
  obtain ⟨c, hc⟩ := hodd
  unfold mHigh
  constructor <;> intro h
  · obtain ⟨d, hd⟩ := h
    refine ⟨d - c * y, ?_⟩
    rw [hc] at hd
    linarith [hd]
  · obtain ⟨d, hd⟩ := h
    refine ⟨d + c * y, ?_⟩
    rw [hc]
    linarith [hd]

theorem even_mLow_iff (n : ℕ) (x y : ℤ) :
    Even (mLow n x y) ↔ Even (y - x) := by
  have hodd : Odd (3 ^ n : ℤ) := Odd.pow ⟨1, rfl⟩
  obtain ⟨c, hc⟩ := hodd
  unfold mLow
  constructor <;> intro h
  · obtain ⟨d, hd⟩ := h
    refine ⟨d + c * x, ?_⟩
    rw [hc] at hd
    linarith [hd]
  · obtain ⟨d, hd⟩ := h
    refine ⟨d - c * x, ?_⟩
    rw [hc]
    linarith [hd]

/-- Arm parities agree iff `m` is even (high regime). -/
theorem parity_eq_iff_even_mHigh (n : ℕ) (x y : ℤ) :
    x % 2 = y % 2 ↔ Even (mHigh n x y) := by
  rw [even_mHigh_iff, Int.even_sub]
  constructor
  · intro h
    constructor <;> intro hev
    · rw [Int.even_iff] at hev ⊢
      omega
    · rw [Int.even_iff] at hev ⊢
      have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
      omega
  · intro h
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hx, hy]
    · exfalso
      exact (by rw [Int.even_iff]; omega : ¬ Even y)
        (h.mpr (Int.even_iff.mpr hx))
    · exfalso
      exact (by rw [Int.even_iff]; omega : ¬ Even x)
        (h.mp (Int.even_iff.mpr hy))
    · rw [hx, hy]

/-- Arm parities agree iff `m` is even (low regime). -/
theorem parity_eq_iff_even_mLow (n : ℕ) (x y : ℤ) :
    x % 2 = y % 2 ↔ Even (mLow n x y) := by
  rw [even_mLow_iff, ← even_mHigh_iff 0]
  exact parity_eq_iff_even_mHigh 0 x y

/-! ### Transitions.  Step relations: `p = 0` is `x = 2 * x'`,
`p = 1` is `2 * x' = 3 * x + 1`, similarly for `y` with `q`. -/

/-- `m` even, `p = q = 0`, high regime: `(k, m/2)`. -/
theorem trans_high_even_p0 {n : ℕ} {x y x' y' : ℤ}
    (hx : x = 2 * x') (hy : y = 2 * y') :
    2 * mHigh n x' y' = mHigh n x y := by
  unfold mHigh; linear_combination hx - (3 : ℤ) ^ n * hy

/-- `m` even, `p = q = 0`, low regime: `(k, m/2)`. -/
theorem trans_low_even_p0 {n : ℕ} {x y x' y' : ℤ}
    (hx : x = 2 * x') (hy : y = 2 * y') :
    2 * mLow n x' y' = mLow n x y := by
  unfold mLow; linear_combination (3 : ℤ) ^ n * hx - hy

/-- `m` even, `p = q = 1`, high regime `k = 2 + n`:
`2 * m' = 3 * m + 3^n - 1`. -/
theorem trans_high_even_p1 {n : ℕ} {x y x' y' : ℤ}
    (hx : 2 * x' = 3 * x + 1) (hy : 2 * y' = 3 * y + 1) :
    2 * mHigh n x' y' = 3 * mHigh n x y + 3 ^ n - 1 := by
  unfold mHigh
  linear_combination (3 : ℤ) ^ n * hy - hx

/-- `m` even, `p = q = 1`, low regime `k = 2 - n`:
`2 * m' = 3 * m + 1 - 3^n`. -/
theorem trans_low_even_p1 {n : ℕ} {x y x' y' : ℤ}
    (hx : 2 * x' = 3 * x + 1) (hy : 2 * y' = 3 * y + 1) :
    2 * mLow n x' y' = 3 * mLow n x y + 1 - 3 ^ n := by
  unfold mLow
  linear_combination hy - (3 : ℤ) ^ n * hx

/-- `m` odd, `p = 0`, `q = 1`, low regime `k = 2 - n`:
`k' = k - 1`, `2 * m' = 3 * m + 1`. -/
theorem trans_low_odd_p0 {n : ℕ} {x y x' y' : ℤ}
    (hx : x = 2 * x') (hy : 2 * y' = 3 * y + 1) :
    2 * mLow (n + 1) x' y' = 3 * mLow n x y + 1 := by
  unfold mLow
  have hpow : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
  rw [hpow]
  linear_combination hy + 3 * (3 : ℤ) ^ n * hx

/-- `m` odd, `p = 1`, `q = 0`, high regime `k = 2 + n`:
`k' = k + 1`, `2 * m' = 3 * m - 1`. -/
theorem trans_high_odd_p1 {n : ℕ} {x y x' y' : ℤ}
    (hx : 2 * x' = 3 * x + 1) (hy : y = 2 * y') :
    2 * mHigh (n + 1) x' y' = 3 * mHigh n x y - 1 := by
  unfold mHigh
  have hpow : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
  rw [hpow]
  linear_combination -3 * (3 : ℤ) ^ n * hy - hx

/-- `m` odd, `p = 0`, `q = 1`, high regime `k = 3 + n`:
`k' = k - 1`, `2 * m' = m + 3^n`. -/
theorem trans_high_odd_p0 {n : ℕ} {x y x' y' : ℤ}
    (hx : x = 2 * x') (hy : 2 * y' = 3 * y + 1) :
    2 * mHigh n x' y' = mHigh (n + 1) x y + 3 ^ n := by
  unfold mHigh
  have hpow : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
  rw [hpow]
  linear_combination (3 : ℤ) ^ n * hy + hx

/-- `m` odd, `p = 1`, `q = 0`, low regime `k = 1 - n`:
`k' = k + 1`, `2 * m' = m - 3^n`. -/
theorem trans_low_odd_p1 {n : ℕ} {x y x' y' : ℤ}
    (hx : 2 * x' = 3 * x + 1) (hy : y = 2 * y') :
    2 * mLow n x' y' = mLow (n + 1) x y - 3 ^ n := by
  unfold mLow
  have hpow : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
  rw [hpow]
  linear_combination -hy - (3 : ℤ) ^ n * hx

/-! ### Entry predecessors of `(2, 0)`. -/

/-- Even-`m` predecessors of `(2, 0)` are `(2, 0)` itself:
`p = 0` gives `2 * m' = m`; `p = 1` at `k = 2` gives `2 * m' = 3 * m`
in either regime (`n = 0`). -/
theorem entry_even {m m' : ℤ} (hm' : m' = 0)
    (h : 2 * m' = m ∨ 2 * m' = 3 * m) : m = 0 := by
  rcases h with h | h <;> omega

/-- Odd-`m`, `p = 0` entry: `k' = k - 1 = 2` forces `k = 3`
(high regime `n = 0` in `trans_high_odd_p0`), and `2 * m' = m + 1 = 0`
forces `m = -1`. -/
theorem entry_odd_p0 {m m' : ℤ} (hm' : m' = 0)
    (h : 2 * m' = m + 1) : m = -1 := by omega

/-- Odd-`m`, `p = 1` entry: `k' = k + 1 = 2` forces `k = 1`
(low regime `n = 0` in `trans_low_odd_p1`), and `2 * m' = m - 1 = 0`
forces `m = 1`. -/
theorem entry_odd_p1 {m m' : ℤ} (hm' : m' = 0)
    (h : 2 * m' = m - 1) : m = 1 := by omega

/-- `(2, 0)` is absorbing: at `k = 2`, `m = 0`, both parities agree
and either step relation gives `m' = 0` in the `n = 0` regime. -/
theorem absorbing_two_zero {x y x' y' : ℤ} (hm : mHigh 0 x y = 0)
    (h : (x = 2 * x' ∧ y = 2 * y') ∨
      (2 * x' = 3 * x + 1 ∧ 2 * y' = 3 * y + 1)) :
    mHigh 0 x' y' = 0 := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h2 := trans_high_even_p0 (n := 0) hx hy
    omega
  · have h2 := trans_high_even_p1 (n := 0) hx hy
    simp at h2
    omega

/-! ### Head state at `t = 6`. -/

/-- Shortcut Collatz step on integers. -/
def T (x : ℤ) : ℤ := if Even x then x / 2 else (3 * x + 1) / 2

theorem T_even {x : ℤ} (hx : Even x) : T x = x / 2 := by
  unfold T; rw [if_pos hx]

theorem T_odd {x : ℤ} (hx : Odd x) : T x = (3 * x + 1) / 2 := by
  unfold T
  rw [if_neg (Int.not_even_iff_odd.mpr hx)]

/-- Head arms: `T^6 (82 + 576u) = 107 + 729u`,
`T^6 (9 * (82 + 576u) - 1) = 935 + 6561u`, hence `k = 0`
(parity words below both have four odd entries) and
`m = y - 9 * x = -28` at `t = 6`. -/
theorem head_state (u : ℤ) :
    T^[6] (82 + 576 * u) = 107 + 729 * u ∧
    T^[6] (9 * (82 + 576 * u) - 1) = 935 + 6561 * u ∧
    (935 + 6561 * u) - 9 * (107 + 729 * u) = -28 := by
  have hB : T^[6] (82 + 576 * u) = 107 + 729 * u := by
    have s1 : T (82 + 576 * u) = 41 + 288 * u := by
      rw [T_even ⟨41 + 288 * u, by ring⟩]; omega
    have s2 : T (41 + 288 * u) = 62 + 432 * u := by
      rw [T_odd ⟨144 * u + 20, by ring⟩]; omega
    have s3 : T (62 + 432 * u) = 31 + 216 * u := by
      rw [T_even ⟨31 + 216 * u, by ring⟩]; omega
    have s4 : T (31 + 216 * u) = 47 + 324 * u := by
      rw [T_odd ⟨108 * u + 15, by ring⟩]; omega
    have s5 : T (47 + 324 * u) = 71 + 486 * u := by
      rw [T_odd ⟨162 * u + 23, by ring⟩]; omega
    have s6 : T (71 + 486 * u) = 107 + 729 * u := by
      rw [T_odd ⟨243 * u + 35, by ring⟩]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s1, s2, s3, s4, s5, s6]
  have hY : T^[6] (9 * (82 + 576 * u) - 1) = 935 + 6561 * u := by
    have e0 : 9 * (82 + 576 * u) - 1 = 737 + 5184 * u := by ring
    have s1 : T (737 + 5184 * u) = 1106 + 7776 * u := by
      rw [T_odd ⟨2592 * u + 368, by ring⟩]; omega
    have s2 : T (1106 + 7776 * u) = 553 + 3888 * u := by
      rw [T_even ⟨553 + 3888 * u, by ring⟩]; omega
    have s3 : T (553 + 3888 * u) = 830 + 5832 * u := by
      rw [T_odd ⟨1944 * u + 276, by ring⟩]; omega
    have s4 : T (830 + 5832 * u) = 415 + 2916 * u := by
      rw [T_even ⟨415 + 2916 * u, by ring⟩]; omega
    have s5 : T (415 + 2916 * u) = 623 + 4374 * u := by
      rw [T_odd ⟨1458 * u + 207, by ring⟩]; omega
    have s6 : T (623 + 4374 * u) = 935 + 6561 * u := by
      rw [T_odd ⟨2187 * u + 311, by ring⟩]; omega
    rw [e0]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s1, s2, s3, s4, s5, s6]
  exact ⟨hB, hY, by ring⟩

/-- Head parity words: `p = 010111`, `q = 101011`, so odd counts
`a = b = 4` and `k = a - b = 0` at `t = 6`. -/
theorem head_parity_words (u : ℤ) :
    [(82 + 576 * u) % 2, (41 + 288 * u) % 2, (62 + 432 * u) % 2,
      (31 + 216 * u) % 2, (47 + 324 * u) % 2, (71 + 486 * u) % 2] =
      [0, 1, 0, 1, 1, 1] ∧
    [(737 + 5184 * u) % 2, (1106 + 7776 * u) % 2, (553 + 3888 * u) % 2,
      (830 + 5832 * u) % 2, (415 + 2916 * u) % 2, (623 + 4374 * u) % 2] =
      [1, 0, 1, 0, 1, 1] := by
  have h1 : (82 + 576 * u) % 2 = 0 := by omega
  have h2 : (41 + 288 * u) % 2 = 1 := by omega
  have h3 : (62 + 432 * u) % 2 = 0 := by omega
  have h4 : (31 + 216 * u) % 2 = 1 := by omega
  have h5 : (47 + 324 * u) % 2 = 1 := by omega
  have h6 : (71 + 486 * u) % 2 = 1 := by omega
  have g1 : (737 + 5184 * u) % 2 = 1 := by omega
  have g2 : (1106 + 7776 * u) % 2 = 0 := by omega
  have g3 : (553 + 3888 * u) % 2 = 1 := by omega
  have g4 : (830 + 5832 * u) % 2 = 0 := by omega
  have g5 : (415 + 2916 * u) % 2 = 1 := by omega
  have g6 : (623 + 4374 * u) % 2 = 1 := by omega
  rw [h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5, g6]
  exact ⟨rfl, rfl⟩

end CollatzConjecture.PairWalk
