import Mathlib

/-!
# Two-phase −1 lemma: forced identity on `−1 + 3^K·s` (abstract core)

Shortcut map `T` on ℤ. For `K : ℕ`, odd `s`, put `c = 3^K * s`, `X = c - 1`,
`Y = 3c - 1` (so `Y = 3X + 2`).

* `part_i`  : `X`, `Y` even, `2 * T X = c - 1`, `T Y = 3 * T X + 1`.
* `merge_iff` : `T (T X) = T (T Y) ↔ T X` odd.
* `odd_TX_iff_phase` : `T X` odd ↔ `s ≡ (-1)^(K+1) [ZMOD 4]`.
* `part_ii` : under that phase, `T (T X) = T (T Y)` and `2 * T (T X) = 3 * T X + 1`.
* `part_iii` : if `s ≡ (-1)^K [ZMOD 4]`, the same holds with `K` replaced by `K+1`.
* `exactly_one_phase` : for every odd `s`, exactly one of the blocks `K`, `K+1` merges.
-/

namespace TwoPhaseMinusOneCore

/-- Shortcut Collatz map on the integers. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_of_even {n : ℤ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_of_odd {n : ℤ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have : ¬ n % 2 = 0 := by omega
  simp [T, this]

/-- The pair on `−1` at block `K`. -/
def X (K : ℕ) (s : ℤ) : ℤ := 3 ^ K * s - 1
def Y (K : ℕ) (s : ℤ) : ℤ := 3 * (3 ^ K * s) - 1

theorem Y_eq (K : ℕ) (s : ℤ) : Y K s = 3 * X K s + 2 := by
  simp [X, Y]; ring

/-- `3^K` mod 4 together with `(-1)^K`. -/
theorem pow_three_mod_four (K : ℕ) :
    ((3 : ℤ) ^ K % 4 = 1 ∧ (-1 : ℤ) ^ K = 1) ∨ ((3 : ℤ) ^ K % 4 = 3 ∧ (-1 : ℤ) ^ K = -1) := by
  induction K with
  | zero => left; simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; rw [h2]; constructor <;> omega
    · left; rw [h2]; constructor <;> omega

theorem odd_three_pow_mul {K : ℕ} {s : ℤ} (hs : s % 2 = 1) : (3 ^ K * s) % 2 = 1 := by
  have h3 : ((3 : ℤ) ^ K) % 2 = 1 := by
    rcases pow_three_mod_four K with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rw [Int.mul_emod, h3, hs]; norm_num

/-- Part (i). -/
theorem part_i (K : ℕ) {s : ℤ} (hs : s % 2 = 1) :
    X K s % 2 = 0 ∧ Y K s % 2 = 0 ∧ 2 * T (X K s) = 3 ^ K * s - 1 ∧
      T (Y K s) = 3 * T (X K s) + 1 := by
  have hc := odd_three_pow_mul (K := K) hs
  set c := 3 ^ K * s with hcdef
  have hX : X K s % 2 = 0 := by simp only [X]; omega
  have hY : Y K s % 2 = 0 := by simp only [Y]; omega
  refine ⟨hX, hY, ?_, ?_⟩
  · rw [T_of_even hX]; simp only [X]; omega
  · rw [T_of_even hX, T_of_even hY]; simp only [X, Y]; omega

/-- Merging at the second iterate happens exactly when `T X` is odd. -/
theorem merge_iff (K : ℕ) {s : ℤ} (hs : s % 2 = 1) :
    T (T (X K s)) = T (T (Y K s)) ↔ T (X K s) % 2 = 1 := by
  obtain ⟨-, -, -, hTY⟩ := part_i K hs
  rw [hTY]
  set u := T (X K s)
  rcases Int.emod_two_eq_zero_or_one u with h | h
  · have h' : (3 * u + 1) % 2 = 1 := by omega
    rw [T_of_even h, T_of_odd h']
    constructor
    · intro e; omega
    · intro e; omega
  · have h' : (3 * u + 1) % 2 = 0 := by omega
    rw [T_of_odd h, T_of_even h']
    simp [h]

/-- `T X` is odd iff `c ≡ 3 (mod 4)`. -/
theorem odd_TX_iff (K : ℕ) {s : ℤ} (hs : s % 2 = 1) :
    T (X K s) % 2 = 1 ↔ (3 ^ K * s) % 4 = 3 := by
  obtain ⟨-, -, h2, -⟩ := part_i K hs
  have hc := odd_three_pow_mul (K := K) hs
  omega

/-- The phase condition: `T X` odd iff `s ≡ (-1)^(K+1) (mod 4)`. -/
theorem odd_TX_iff_phase (K : ℕ) {s : ℤ} (hs : s % 2 = 1) :
    T (X K s) % 2 = 1 ↔ s ≡ (-1) ^ (K + 1) [ZMOD 4] := by
  rw [odd_TX_iff K hs, Int.ModEq, pow_succ, Int.mul_emod]
  rcases pow_three_mod_four K with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; omega
  · rw [h1, h2]; omega

/-- Merging at the second iterate iff the phase condition. -/
theorem merge_iff_phase (K : ℕ) {s : ℤ} (hs : s % 2 = 1) :
    T (T (X K s)) = T (T (Y K s)) ↔ s ≡ (-1) ^ (K + 1) [ZMOD 4] :=
  (merge_iff K hs).trans (odd_TX_iff_phase K hs)

/-- Part (ii). -/
theorem part_ii (K : ℕ) {s : ℤ} (hs : s % 2 = 1) (hph : s ≡ (-1) ^ (K + 1) [ZMOD 4]) :
    T (X K s) % 2 = 1 ∧ T (T (X K s)) = T (T (Y K s)) ∧
      2 * T (T (X K s)) = 3 * T (X K s) + 1 := by
  have hodd := (odd_TX_iff_phase K hs).2 hph
  refine ⟨hodd, (merge_iff K hs).2 hodd, ?_⟩
  rw [T_of_odd hodd]; omega

/-- Part (iii): the other phase merges at the shifted block `K+1`. -/
theorem part_iii (K : ℕ) {s : ℤ} (hs : s % 2 = 1) (hph : s ≡ (-1) ^ K [ZMOD 4]) :
    T (X (K + 1) s) % 2 = 1 ∧ T (T (X (K + 1) s)) = T (T (Y (K + 1) s)) ∧
      2 * T (T (X (K + 1) s)) = 3 * T (X (K + 1) s) + 1 := by
  apply part_ii (K + 1) hs
  have : ((-1 : ℤ) ^ (K + 1 + 1)) = (-1) ^ K := by
    rw [pow_succ, pow_succ]; ring
  rw [this]; exact hph

/-- Corollary: for every odd `s`, exactly one of the blocks `K`, `K+1` merges at the
second iterate. -/
theorem exactly_one_phase (K : ℕ) {s : ℤ} (hs : s % 2 = 1) :
    (T (T (X K s)) = T (T (Y K s)) ∧ T (T (X (K + 1) s)) ≠ T (T (Y (K + 1) s))) ∨
    (T (T (X K s)) ≠ T (T (Y K s)) ∧ T (T (X (K + 1) s)) = T (T (Y (K + 1) s))) := by
  simp only [ne_eq]
  rw [merge_iff K hs, merge_iff (K + 1) hs, odd_TX_iff K hs, odd_TX_iff (K + 1) hs]
  have hc := odd_three_pow_mul (K := K) hs
  have e : (3 : ℤ) ^ (K + 1) * s = 3 * (3 ^ K * s) := by ring
  rw [e]
  generalize 3 ^ K * s = c at hc ⊢
  rcases (show c % 4 = 1 ∨ c % 4 = 3 by omega) with h | h
  · right; exact ⟨by omega, by omega⟩
  · left; exact ⟨by omega, by omega⟩

end TwoPhaseMinusOneCore
