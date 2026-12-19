import Mathlib

/-!
# H1 deep-cylinder siblings: forced endpoints are Θ(B) (no s-descent)

Formalizes the forced-segment identities of note n-33cae5ea2d §3 (part lean-4db297d2c376).

Coordinates: `X = 37 + 243 q = 2^s * m`, `B = 82 + 576 q` (so `27 B = 64 X - 154`),
`L = 107 + 729 q = 3 X - 4`, `U = 935 + 6561 q = 27 X - 64`; `T` is the shortcut map on ℤ.

* `lower_segment` : if `s = j + r + 2` then `T^(2+j) L = 3^(j+1) * 2^r * m - 1`.
* `lower_min` : if `s = r + 2` then `T^2 L = 3 * 2^r * m - 1` and
  `256 * T^2 L = 81 * B + 206`, i.e. `T^2 L = 81B/256 + 103/128`.
* `upper_segment` : if `s = j + r + 6` then `T^(6+j) U = 3^(j+3) * 2^r * m - 1`.
* `upper_min` : if `s = r + 6` then `T^6 U = 27 * 2^r * m - 1` and
  `4096 * T^6 U = 729 * B + 62`, i.e. `T^6 U = 729B/4096 + 31/2048`.

The constants `-4`, `-64` cap the halving phase at 2 resp. 6 steps, so the forced minima are
fixed multiples of `B` independent of `s`. Oddness of `m` is not needed for these identities.
-/

namespace H1SiblingForcedEndpoints

/-- Shortcut Collatz map on the integers. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_of_even {n : ℤ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_of_odd {n : ℤ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have : ¬ n % 2 = 0 := by omega
  simp [T, this]

/-- `k` halvings of `2^k * y`. -/
theorem halve (k : ℕ) (y : ℤ) : T^[k] (2 ^ k * y) = y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h : (2 : ℤ) ^ (k + 1) * y = 2 * (2 ^ k * y) := by ring
    rw [h, T_of_even (n := 2 * (2 ^ k * y)) (by omega)]
    have h2 : 2 * (2 ^ k * y) / 2 = 2 ^ k * y := by omega
    rw [h2, ih]

/-- `j` odd steps from `2^j * a - 1`: the rising segment. -/
theorem rise (j : ℕ) (a : ℤ) : T^[j] (2 ^ j * a - 1) = 3 ^ j * a - 1 := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have h : (2 : ℤ) ^ (j + 1) * a - 1 = 2 * (2 ^ j * a) - 1 := by ring
    rw [h, T_of_odd (n := 2 * (2 ^ j * a) - 1) (by omega)]
    have h2 : (3 * (2 * (2 ^ j * a) - 1) + 1) / 2 = 2 ^ j * (3 * a) - 1 := by
      have e : 3 * (2 * (2 ^ j * a) - 1) + 1 = 2 * (2 ^ j * (3 * a) - 1) := by ring
      rw [e]; omega
    rw [h2, ih]; ring

/-- Coordinate relations: `L = 3X - 4`, `U = 27X - 64`, `27B = 64X - 154`. -/
theorem coords (q : ℤ) :
    107 + 729 * q = 3 * (37 + 243 * q) - 4 ∧
    935 + 6561 * q = 27 * (37 + 243 * q) - 64 ∧
    27 * (82 + 576 * q) = 64 * (37 + 243 * q) - 154 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Lower forced segment: two halvings then `j` odd steps. -/
theorem lower_segment (q m : ℤ) (j r : ℕ) (hX : 37 + 243 * q = 2 ^ (j + r + 2) * m) :
    T^[2 + j] (107 + 729 * q) = 3 ^ (j + 1) * 2 ^ r * m - 1 := by
  have hL : 107 + 729 * q = 2 ^ 2 * (2 ^ j * (3 * 2 ^ r * m) - 1) := by
    linear_combination 3 * hX
  rw [show 2 + j = j + 2 by omega, Function.iterate_add_apply, hL, halve, rise]
  ring

/-- Lower forced minimum `T^2 L = 81B/256 + 103/128`. -/
theorem lower_min (q m : ℤ) (r : ℕ) (hX : 37 + 243 * q = 2 ^ (r + 2) * m) :
    T^[2] (107 + 729 * q) = 3 * 2 ^ r * m - 1 ∧
      256 * T^[2] (107 + 729 * q) = 81 * (82 + 576 * q) + 206 := by
  have hL : 107 + 729 * q = 2 ^ 2 * (3 * 2 ^ r * m - 1) := by
    linear_combination 3 * hX
  rw [hL, halve]
  exact ⟨rfl, by linear_combination (-192) * hX⟩

/-- Upper forced segment: six halvings then `j` odd steps. -/
theorem upper_segment (q m : ℤ) (j r : ℕ) (hX : 37 + 243 * q = 2 ^ (j + r + 6) * m) :
    T^[6 + j] (935 + 6561 * q) = 3 ^ (j + 3) * 2 ^ r * m - 1 := by
  have hU : 935 + 6561 * q = 2 ^ 6 * (2 ^ j * (27 * 2 ^ r * m) - 1) := by
    linear_combination 27 * hX
  rw [show 6 + j = j + 6 by omega, Function.iterate_add_apply, hU, halve, rise]
  ring

/-- Upper forced minimum `T^6 U = 729B/4096 + 31/2048`. -/
theorem upper_min (q m : ℤ) (r : ℕ) (hX : 37 + 243 * q = 2 ^ (r + 6) * m) :
    T^[6] (935 + 6561 * q) = 27 * 2 ^ r * m - 1 ∧
      4096 * T^[6] (935 + 6561 * q) = 729 * (82 + 576 * q) + 62 := by
  have hU : 935 + 6561 * q = 2 ^ 6 * (27 * 2 ^ r * m - 1) := by
    linear_combination 27 * hX
  rw [hU, halve]
  exact ⟨rfl, by linear_combination (-1728) * hX⟩

/-- `s`-indexed form of the lower segment: for `2 ≤ s` and `j ≤ s - 2`. -/
theorem lower_segment_s (q m : ℤ) (s j : ℕ) (hs : 2 ≤ s) (hj : j ≤ s - 2)
    (hX : 37 + 243 * q = 2 ^ s * m) :
    T^[2 + j] (107 + 729 * q) = 3 ^ (j + 1) * 2 ^ (s - j - 2) * m - 1 := by
  apply lower_segment q m j (s - j - 2)
  rw [hX, show j + (s - j - 2) + 2 = s by omega]

/-- `s`-indexed form of the upper segment: for `6 ≤ s` and `j ≤ s - 6`. -/
theorem upper_segment_s (q m : ℤ) (s j : ℕ) (hs : 6 ≤ s) (hj : j ≤ s - 6)
    (hX : 37 + 243 * q = 2 ^ s * m) :
    T^[6 + j] (935 + 6561 * q) = 3 ^ (j + 3) * 2 ^ (s - j - 6) * m - 1 := by
  apply upper_segment q m j (s - j - 6)
  rw [hX, show j + (s - j - 6) + 6 = s by omega]

end H1SiblingForcedEndpoints
