import Mathlib

/-!
# Guarded paid prefixes (n-c498a98523), constructive part

* an odd run of length `A` multiplies by at least `(3/2)^A`;
* the `O^8 H` guard: after 8 odd steps and one more step the value exceeds `2x`;
* odd padding protects a lower bound through `k` worst-case later steps;
* the mixed entry `X = (27c−2)/4` lies below `2 n₁ = 2(4B−1)` when `c < B`;
* the absolute receiver with `ℓ = 37`, `9B < X ≤ (27/2)B` lies above `2n₁` and pays at
  `K = 196609`: `K·y < B` with `y = 2^37 (X+1)/3^37 − 1`.
-/

namespace CollatzConjecture.GuardedPaidPrefix

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

theorem T_ge (x : ℕ) : x ≤ 2 * T x := by
  unfold T; split_ifs <;> omega

theorem T_odd {x : ℕ} (h : x % 2 = 1) : 3 * x ≤ 2 * T x := by
  unfold T; rw [if_pos h]; omega

theorem iter_ge : ∀ k x, x ≤ 2 ^ k * T^[k] x
  | 0, x => by simp
  | k + 1, x => by
    rw [Function.iterate_succ_apply, pow_succ]
    have h2 := Nat.mul_le_mul_left 2 (iter_ge k (T x))
    calc x ≤ 2 * T x := T_ge x
      _ ≤ 2 * (2 ^ k * T^[k] (T x)) := h2
      _ = 2 ^ k * 2 * T^[k] (T x) := by ring

/-- An odd run of length `A` gains at least `(3/2)^A`. -/
theorem odd_run : ∀ A x, (∀ i < A, T^[i] x % 2 = 1) → 3 ^ A * x ≤ 2 ^ A * T^[A] x
  | 0, x, _ => by simp
  | A + 1, x, h => by
    have h0 : x % 2 = 1 := by simpa using h 0 (Nat.succ_pos A)
    have hs : ∀ i < A, T^[i] (T x) % 2 = 1 := fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [Function.iterate_succ_apply] at this
    have ih := odd_run A (T x) hs
    rw [Function.iterate_succ_apply]
    calc 3 ^ (A + 1) * x = 3 ^ A * (3 * x) := by ring
      _ ≤ 3 ^ A * (2 * T x) := Nat.mul_le_mul_left _ (T_odd h0)
      _ = 2 * (3 ^ A * T x) := by ring
      _ ≤ 2 * (2 ^ A * T^[A] (T x)) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (A + 1) * T^[A] (T x) := by ring

/-- The `O^8 H` guard: eight odd steps and one further step of any parity leave a value
above `2x`. -/
theorem guard {x : ℕ} (hx : 0 < x) (h : ∀ i < 8, T^[i] x % 2 = 1) : 2 * x < T^[9] x := by
  have h1 := odd_run 8 x h
  have h2 := T_ge (T^[8] x)
  rw [Function.iterate_succ_apply']
  rw [show (3:ℕ) ^ 8 = 6561 by norm_num, show (2:ℕ) ^ 8 = 256 by norm_num] at h1
  omega

/-- Odd padding: after `A` odd steps, any `j` further steps of any parity keep
`3^A x ≤ 2^(j+A) T^[j+A] x`. -/
theorem padding {A x : ℕ} (h : ∀ i < A, T^[i] x % 2 = 1) (j : ℕ) :
    3 ^ A * x ≤ 2 ^ (j + A) * T^[j + A] x := by
  rw [Function.iterate_add_apply, pow_add]
  calc 3 ^ A * x ≤ 2 ^ A * T^[A] x := odd_run A x h
    _ ≤ 2 ^ A * (2 ^ j * T^[j] (T^[A] x)) := Nat.mul_le_mul_left _ (iter_ge j _)
    _ = 2 ^ j * 2 ^ A * T^[j] (T^[A] x) := by ring

/-- Protection through `k` worst-case steps: if `2^(k+A) m ≤ 3^A x` then the orbit stays
`≥ m` for every `j ≤ k` steps after the padding. -/
theorem padding_protects {A x m k : ℕ} (h : ∀ i < A, T^[i] x % 2 = 1)
    (hm : 2 ^ (k + A) * m ≤ 3 ^ A * x) {j : ℕ} (hj : j ≤ k) : m ≤ T^[j + A] x := by
  have h1 := padding h j
  have h2 : 2 ^ (j + A) ≤ 2 ^ (k + A) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (j + A) * m ≤ 2 ^ (j + A) * T^[j + A] x :=
    le_trans (Nat.mul_le_mul_right m h2) (le_trans hm h1)
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- The affordable mixed entry is below `2 n₁`: `c < B ⇒ (27c−2)/4 < 2(4B−1)`. -/
theorem entry_below (c B : ℕ) (h : c < B) :
    ((27 * c : ℚ) - 2) / 4 < 2 * (4 * B - 1) := by
  have hcB : (c : ℚ) + 1 ≤ B := by exact_mod_cast h
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- The receiver band `9 < X/B` lies above `2 n₁ = 2(4B−1)`. -/
theorem receiver_above (B X : ℚ) (hB : 0 < B) (hX : 9 * B < X) : 2 * (4 * B - 1) < X := by
  linarith

/-- The `ℓ = 37` numeric price: `(27/2)·K < (3/2)^37` with `K = 196609`. -/
theorem price37 : (27 / 2 : ℚ) * 196609 < (3 / 2) ^ 37 := by norm_num

/-- The absolute receiver pays at `K = 196609`: for `X ≤ (27/2) B` the ordinary receiver
`y = 2^37 (X+1)/3^37 − 1` satisfies `K·y < B`. -/
theorem receiver_pays (B X : ℚ) (hB : 0 < B) (hX : X ≤ 27 / 2 * B) :
    196609 * (2 ^ 37 * (X + 1) / 3 ^ 37 - 1) < B := by
  have e : (196609 : ℚ) * (2 ^ 37 * (X + 1) / 3 ^ 37 - 1)
      = (196609 * 2 ^ 37 / 3 ^ 37) * X + ((196609 * 2 ^ 37 / 3 ^ 37) - 196609) := by ring
  rw [e]
  have hc0 : (0 : ℚ) ≤ 196609 * 2 ^ 37 / 3 ^ 37 := by positivity
  have h1 : (196609 * 2 ^ 37 / 3 ^ 37 : ℚ) * (27 / 2) < 1 := by norm_num
  have h2 := mul_le_mul_of_nonneg_left hX hc0
  have h3 : (196609 * 2 ^ 37 / 3 ^ 37 : ℚ) - 196609 < 0 := by norm_num
  have h4 := mul_lt_mul_of_pos_right h1 hB
  nlinarith

end CollatzConjecture.GuardedPaidPrefix
