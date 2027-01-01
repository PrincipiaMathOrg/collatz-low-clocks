import Mathlib

/-!
# Carry depletion for 3-adic offsets (n-ee126940e4, audit n-c6bdef1fe8)

The integer form of the rational-carry lemma in n-ee126940e4. Write the shortcut map
`T x = x/2` (even), `(3x+1)/2` (odd) on `ℤ`. Suppose `3^k x = 2^(j+1) F + A`.

* `parity_eq`: `x ≡ A (mod 2)`. The parities of `x` are read off the carry `A`.
* `step_even`: if `A` is even, `3^k (T x) = 2^j F + A/2`.
* `step_odd`: if `A` is odd and `k = k'+1`, `3^k' (T x) = 2^j F + (A + 3^k')/2`.
* `step_odd_zero`: if `k = 0` and `A` is odd, `T x = 2^j (3F) + (3A+1)/2`.

Iterating these gives the identity `T^n R = 2^(L-n) 3^(o_n - s) F + c_n` of the note
(with `c_n = A_n / 3^(k_n)`), as checked numerically in n-c6bdef1fe8.

* `iterate_le`: for `y ≥ 1`, `2^n · T^n y ≤ 4^q · y`, where `q` is the number of odd
  steps among the first `n`. This is the inequality behind `L - τ < 2 q_s + s + 6`.
-/

namespace CollatzConjecture.CarryDepletion

/-- The shortcut map on integers. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem pow3_odd (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

theorem parity_eq {k j : ℕ} {x F A : ℤ} (h : 3 ^ k * x = 2 ^ (j + 1) * F + A) :
    x % 2 = A % 2 := by
  have h3 : (3 : ℤ) ^ k % 2 = 1 := pow3_odd k
  have h2 : (2 : ℤ) ^ (j + 1) * F % 2 = 0 := by
    rw [pow_succ]; rw [show (2:ℤ) ^ j * 2 * F = 2 * (2 ^ j * F) by ring]; simp
  have := congrArg (· % 2) h
  rw [Int.mul_emod, h3, one_mul, Int.emod_emod_of_dvd _ (by norm_num : (2:ℤ) ∣ 2),
    Int.add_emod, h2, zero_add, Int.emod_emod_of_dvd _ (by norm_num : (2:ℤ) ∣ 2)] at this
  exact this

theorem step_even {k j : ℕ} {x F A : ℤ} (h : 3 ^ k * x = 2 ^ (j + 1) * F + A)
    (hA : A % 2 = 0) : 3 ^ k * T x = 2 ^ j * F + A / 2 := by
  have hx : x % 2 = 0 := (parity_eq h).trans hA
  unfold T; rw [if_pos hx]
  obtain ⟨a, rfl⟩ : 2 ∣ A := Int.dvd_of_emod_eq_zero hA
  obtain ⟨y, rfl⟩ : 2 ∣ x := Int.dvd_of_emod_eq_zero hx
  rw [Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  have : 2 * (3 ^ k * y) = 2 * (2 ^ j * F + a) := by rw [pow_succ] at h; linarith
  linarith

theorem step_odd {k' j : ℕ} {x F A : ℤ} (h : 3 ^ (k' + 1) * x = 2 ^ (j + 1) * F + A)
    (hA : A % 2 = 1) : 3 ^ k' * T x = 2 ^ j * F + (A + 3 ^ k') / 2 := by
  have hx : x % 2 = 1 := (parity_eq h).trans hA
  unfold T; rw [if_neg (by omega)]
  have h3 : (3 : ℤ) ^ k' % 2 = 1 := pow3_odd k'
  obtain ⟨u, hu⟩ : 2 ∣ 3 * x + 1 := by omega
  obtain ⟨v, hv⟩ : 2 ∣ A + 3 ^ k' := by omega
  rw [hu, hv, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  have : 2 * (3 ^ k' * u) = 2 * (2 ^ j * F + v) := by
    calc 2 * (3 ^ k' * u) = 3 ^ k' * (3 * x + 1) := by rw [hu]; ring
      _ = 3 ^ (k' + 1) * x + 3 ^ k' := by ring
      _ = 2 ^ (j + 1) * F + (A + 3 ^ k') := by rw [h]; ring
      _ = 2 * (2 ^ j * F + v) := by rw [hv]; ring
  linarith

theorem step_odd_zero {j : ℕ} {x F A : ℤ} (h : x = 2 ^ (j + 1) * F + A)
    (hA : A % 2 = 1) : T x = 2 ^ j * (3 * F) + (3 * A + 1) / 2 := by
  have hx : x % 2 = 1 := (parity_eq (k := 0) (by simpa using h)).trans hA
  unfold T; rw [if_neg (by omega)]
  obtain ⟨v, hv⟩ : 2 ∣ 3 * A + 1 := by omega
  rw [hv, Int.mul_ediv_cancel_left _ (by norm_num), h]
  have : 3 * (2 ^ (j + 1) * F + A) + 1 = 2 * (2 ^ j * (3 * F) + v) := by
    rw [pow_succ]; linarith
  rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Number of odd steps among the first `n` steps from `y`. -/
def odds (y : ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => odds y n + (if (T^[n] y) % 2 = 0 then 0 else 1)

theorem T_pos {y : ℤ} (hy : 1 ≤ y) : 1 ≤ T y := by
  unfold T; split_ifs with h <;> omega

theorem two_T_le {y : ℤ} (hy : 1 ≤ y) :
    2 * T y ≤ (if y % 2 = 0 then 1 else 4) * y := by
  unfold T; split_ifs with h <;> omega

theorem iterate_pos {y : ℤ} (hy : 1 ≤ y) (n : ℕ) : 1 ≤ T^[n] y := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Function.iterate_succ_apply']; exact T_pos ih

/-- `2^n · T^n y ≤ 4^q · y` with `q` the number of odd steps. -/
theorem iterate_le {y : ℤ} (hy : 1 ≤ y) (n : ℕ) :
    2 ^ n * T^[n] y ≤ 4 ^ odds y n * y := by
  induction n with
  | zero => simp [odds]
  | succ n ih =>
    have hp := iterate_pos hy n
    have h2 := two_T_le hp
    rw [Function.iterate_succ_apply', pow_succ, odds]
    split_ifs at h2 ⊢ with h
    · calc 2 ^ n * 2 * T (T^[n] y) = 2 ^ n * (2 * T (T^[n] y)) := by ring
        _ ≤ 2 ^ n * (1 * T^[n] y) := by gcongr
        _ = 2 ^ n * T^[n] y := by ring
        _ ≤ 4 ^ (odds y n + 0) * y := by simpa using ih
    · calc 2 ^ n * 2 * T (T^[n] y) = 2 ^ n * (2 * T (T^[n] y)) := by ring
        _ ≤ 2 ^ n * (4 * T^[n] y) := by gcongr
        _ = 4 * (2 ^ n * T^[n] y) := by ring
        _ ≤ 4 * (4 ^ odds y n * y) := by gcongr
        _ = 4 ^ (odds y n + 1) * y := by ring

end CollatzConjecture.CarryDepletion

#print axioms CollatzConjecture.CarryDepletion.step_odd
#print axioms CollatzConjecture.CarryDepletion.iterate_le
