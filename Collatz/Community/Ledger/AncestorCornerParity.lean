import Collatz.Community.Ledger.PhiFactorBounds
import Collatz.Community.Ledger.PhiReachBound

/-!
# Ancestor families and the 2-adic corner incompatibility

`T = shortcutStep`; for `T^t x = 1` put `A t x = o - e = 2·odd t x - t` (as an integer).

* `pow_two_reach`, `nine_pow`: if `9C - 1 = 2^r` then `T^r (9C-1) = 1` and `A = -r`.
* `double_reach`, `mersenne_double`: if `T^t (2^m - 1) = 1` then
  `T^(t+1) (2^(m+1) - 2) = 1` and `A(2^(m+1) - 2) = A(2^m - 1) - 1`.
* `all_odd_iff`: the first `k` steps of `C` are all odd iff `2^k ∣ C + 1`.
* `all_even_iff`: the first `k` steps of `x` are all even iff `2^k ∣ x`
  (for `x = 9C - 1`: iff `9C ≡ 1 [MOD 2^k]`).
* `corner_incompatible`: for `k ≥ 3` the two extremes cannot hold together.
-/

namespace CollatzConjecture.AncestorCornerParity

open ShadowClockFArithmetic (odd)
open PhiReachBound (step_even step_odd)

/-- `A = o - e` along `t` steps. -/
def A (t x : ℕ) : ℤ := 2 * (odd t x : ℤ) - t

theorem pow_two_reach (r : ℕ) : shortcutStep^[r] (2 ^ r) = 1 ∧ A r (2 ^ r) = -r := by
  have h1 := PhiFactorBounds.halve_iter r 1
  have h2 := PhiFactorBounds.halve_odd r 1
  rw [mul_one] at h1 h2
  refine ⟨h1, ?_⟩
  simp [A, h2]

theorem nine_pow {C r : ℕ} (h : 9 * C - 1 = 2 ^ r) :
    shortcutStep^[r] (9 * C - 1) = 1 ∧ A r (9 * C - 1) = -r := by
  rw [h]; exact pow_two_reach r

theorem double_step (y : ℕ) : shortcutStep (2 * y) = y := by
  rw [step_even (x := 2 * y) (by omega)]; omega

theorem double_reach {t y : ℕ} (h : shortcutStep^[t] y = 1) :
    shortcutStep^[t + 1] (2 * y) = 1 ∧ A (t + 1) (2 * y) = A t y - 1 := by
  refine ⟨by rw [Function.iterate_succ_apply, double_step, h], ?_⟩
  have h0 : 2 * y % 2 = 0 := by omega
  simp only [A, odd.eq_2, double_step, h0, zero_add]
  push_cast; ring

theorem mersenne_double {m t : ℕ} (h : shortcutStep^[t] (2 ^ m - 1) = 1) :
    shortcutStep^[t + 1] (2 ^ (m + 1) - 2) = 1 ∧
      A (t + 1) (2 ^ (m + 1) - 2) = A t (2 ^ m - 1) - 1 := by
  have e : 2 ^ (m + 1) - 2 = 2 * (2 ^ m - 1) := by rw [pow_succ]; omega
  rw [e]; exact double_reach h

theorem all_odd_iff (k : ℕ) : ∀ C : ℕ,
    (∀ i < k, shortcutStep^[i] C % 2 = 1) ↔ 2 ^ k ∣ C + 1 := by
  induction k with
  | zero => intro C; simp
  | succ k ih =>
    intro C
    have hcop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left k (by norm_num)
    constructor
    · intro h
      have h0 : C % 2 = 1 := by simpa using h 0 (by omega)
      have hT := (ih (shortcutStep C)).mp (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      rw [step_odd h0] at hT
      obtain ⟨u, hu⟩ : ∃ u, C + 1 = 2 * u := ⟨(C + 1) / 2, by omega⟩
      rw [show (3 * C + 1) / 2 + 1 = 3 * u by omega] at hT
      have hu' : 2 ^ k ∣ u := by
        first
          | exact hcop.dvd_of_dvd_mul_left hT
          | exact hcop.dvd_of_dvd_mul_right hT
          | exact hcop.dvd_of_dvd_mul_left (by rwa [mul_comm] at hT)
          | exact hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hT)
      rw [hu, pow_succ']
      exact Nat.mul_dvd_mul_left 2 hu'
    · intro h
      have h2 : 2 ∣ C + 1 := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) h
      have h0 : C % 2 = 1 := by omega
      obtain ⟨u, hu⟩ : ∃ u, C + 1 = 2 * u := ⟨(C + 1) / 2, by omega⟩
      rw [hu, pow_succ'] at h
      have hu' : 2 ^ k ∣ u := (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h
      have hT : 2 ^ k ∣ shortcutStep C + 1 := by
        rw [step_odd h0, show (3 * C + 1) / 2 + 1 = 3 * u by omega]
        exact Dvd.dvd.mul_left hu' 3
      have hall := (ih (shortcutStep C)).mpr hT
      intro i hi
      cases i with
      | zero => simpa using h0
      | succ i => rw [Function.iterate_succ_apply]; exact hall i (by omega)

theorem all_even_iff (k : ℕ) : ∀ x : ℕ,
    (∀ i < k, shortcutStep^[i] x % 2 = 0) ↔ 2 ^ k ∣ x := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    constructor
    · intro h
      have h0 : x % 2 = 0 := by simpa using h 0 (by omega)
      have hT := (ih (shortcutStep x)).mp (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      obtain ⟨u, hu⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
      rw [step_even h0, show x / 2 = u by omega] at hT
      rw [hu, pow_succ']
      exact Nat.mul_dvd_mul_left 2 hT
    · intro h
      have h2 : 2 ∣ x := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) h
      have h0 : x % 2 = 0 := by omega
      obtain ⟨u, hu⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
      have hT : 2 ^ k ∣ shortcutStep x := by
        rw [step_even h0, show x / 2 = u by omega]
        rw [hu, pow_succ'] at h
        exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h
      have hall := (ih (shortcutStep x)).mpr hT
      intro i hi
      cases i with
      | zero => simpa using h0
      | succ i => rw [Function.iterate_succ_apply]; exact hall i (by omega)

theorem corner_incompatible {k C : ℕ} (hk : 3 ≤ k) :
    ¬ ((∀ i < k, shortcutStep^[i] C % 2 = 1) ∧
        (∀ i < k, shortcutStep^[i] (9 * C - 1) % 2 = 0)) := by
  rintro ⟨h1, h2⟩
  have d1 := (all_odd_iff k C).mp h1
  have d2 := (all_even_iff k (9 * C - 1)).mp h2
  have h8 : 8 ∣ 2 ^ k := by simpa using Nat.pow_dvd_pow 2 hk
  have e1 := dvd_trans h8 d1
  have e2 := dvd_trans h8 d2
  omega

end CollatzConjecture.AncestorCornerParity
