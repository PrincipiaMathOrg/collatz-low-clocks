import Mathlib

namespace LowOddPreimage

/-- 3-adic exponent bound: if `3^a ∣ 2^b * 3^c` then `a ≤ c`. -/
theorem pow_three_le_of_dvd {a b c : ℕ} (h : 3 ^ a ∣ 2 ^ b * 3 ^ c) :
    a ≤ c := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨u, hu⟩ := h
  have hsplit : 3 ^ a = 3 ^ c * 3 ^ (a - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at hu
  have hcancel : 2 ^ b = 3 ^ (a - c) * u := by
    apply Nat.mul_right_cancel (m := 3 ^ c) (by positivity)
    rw [hu]
    ring
  have h3 : 3 ∣ 2 ^ b := by
    rw [hcancel]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : a - c ≠ 0)) u
  have h32 : (3 : ℕ) ∣ 2 := by
    have := (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).dvd_of_dvd_pow h3
    exact this
  norm_num at h32

/-- Slope-equality exponent bound from the finite signed-centre search:
`3^(19+e+m) * n' = 2^(d+m+J) * 3^(L+k)` forces `e + m ≤ L + k - 19`
(stated without subtraction as `19 + e + m ≤ L + k`). -/
theorem slope_exponent_bound {e m d J L k n' : ℕ}
    (h : 3 ^ (19 + e + m) * n' = 2 ^ (d + m + J) * 3 ^ (L + k)) :
    19 + e + m ≤ L + k := by
  apply pow_three_le_of_dvd (b := d + m + J)
  use n'
  rw [← h]

/-- Fee constant factorisation: `D = 61917364224 = 2^20 * 3^10`. -/
theorem fee_constant : (61917364224 : ℕ) = 2 ^ 20 * 3 ^ 10 := by
  norm_num

/-- Inverse parity word centre: for word length `d`, odd count `h`, and
`S = Σ_i 2^(b_i) * 3^(h-1-i)`, the unique rational preimage of `-1` is
`-(2^d + S) / 3^h`. It is negative when `S ≥ 0`, and it is the unique
solution of `3^h * x + (2^d + S) = 0`. -/
def centre (d h : ℕ) (S : ℚ) : ℚ := -(2 ^ d + S) / 3 ^ h

theorem centre_neg {d h : ℕ} {S : ℚ} (hS : 0 ≤ S) : centre d h S < 0 := by
  unfold centre
  apply div_neg_of_neg_of_pos
  · have : (0 : ℚ) < 2 ^ d + S := by positivity
    linarith
  · positivity

theorem centre_eq {d h : ℕ} {S x : ℚ}
    (hx : 3 ^ h * x + (2 ^ d + S) = 0) : x = centre d h S := by
  unfold centre
  have h3 : (3 : ℚ) ^ h ≠ 0 := by positivity
  rw [eq_div_iff h3]
  linarith [hx]

theorem centre_satisfies (d h : ℕ) (S : ℚ) :
    3 ^ h * centre d h S + (2 ^ d + S) = 0 := by
  unfold centre
  field_simp
  ring

/-- Completeness package: the exhaustive enumeration (every feasible
common `-1` signed donor has one of the two finite inverse parity words,
the `22/23/21` exclusion, and the exact `1/6/1` minima at depths
`23/24/22`) is kept as an explicit hypothesis. The slope-exponent
bound and centre formula above are the proved finite-search inputs;
the enumeration replay, receiver-table instantiation, and physical
coverage identification remain explicit remaining inputs. -/
theorem completeness_package {feasible enumerated : Prop}
    {minima : ℕ × ℕ × ℕ}
    (henum : feasible → enumerated) (hmin : minima = (1, 6, 1))
    (hfeas : feasible) : enumerated ∧ minima = (1, 6, 1) :=
  ⟨henum hfeas, hmin⟩

end LowOddPreimage
