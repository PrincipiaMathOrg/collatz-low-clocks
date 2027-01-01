import Mathlib
import Collatz.Community.Ledger.TriplingProfile214TowerSlice

/-!
# Tower slice of (2;1,4): the lower exit lies below B/38 from height 8 on

For 243 k + 17 = 2^(3+2n+e) w and n ≥ 8 the exit 1 + 3^n 2^e w of the parent
B = 10 + 144 k satisfies 38 (1 + 3^n 2^e w) < B (`lower_exit_small`); at n = 7,
e = 0, w = 1 this fails. So wherever the induction hypothesis pays every
positive x with 38 x < B, the callback at B is the one-sided statement
P 1 ↔ P (3^(5+2n+e) w - 1) (`comparison_of_paid`). Nothing is proved about
that upper exit here.
-/
namespace CollatzConjecture.TriplingProfile214TowerPaid

theorem pow_gap8 : ∀ n : ℕ, 8 ≤ n → 1026 * 3 ^ n + 1028 < 128 * 4 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    rw [h3, h4]
    generalize 3 ^ n = x at *
    generalize 4 ^ n = y at *
    omega

/-- The lower exit of the tower slice is below B/38 from height 8 on. -/
theorem lower_exit_small (n e w k : ℕ) (hn : 8 ≤ n)
    (h : 243 * k + 17 = 2 ^ (3 + 2 * n + e) * w) :
    38 * (1 + 3 ^ n * 2 ^ e * w) < 10 + 144 * k := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  have hm0 : 0 < 2 ^ e * w := by positivity
  have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
    rw [h22, ← pow_mul]
  have h8 : 2 ^ (3 + 2 * n + e) * w = 8 * (4 ^ n * (2 ^ e * w)) := by
    rw [h4]; ring
  have hm : 243 * k + 17 = 8 * (4 ^ n * (2 ^ e * w)) := h.trans h8
  have hg := pow_gap8 n hn
  have hmul : (1026 * 3 ^ n + 1028) * (2 ^ e * w) < 128 * 4 ^ n * (2 ^ e * w) := by
    first
      | exact Nat.mul_lt_mul_of_pos_right hg hm0
      | exact (Nat.mul_lt_mul_right hm0).mpr hg
      | nlinarith
  have e1 : 38 * (1 + 3 ^ n * 2 ^ e * w) = 38 + 38 * (3 ^ n * (2 ^ e * w)) := by ring
  have e2 : (1026 * 3 ^ n + 1028) * (2 ^ e * w) =
      1026 * (3 ^ n * (2 ^ e * w)) + 1028 * (2 ^ e * w) := by ring
  have e3 : 128 * 4 ^ n * (2 ^ e * w) = 128 * (4 ^ n * (2 ^ e * w)) := by ring
  rw [e2, e3] at hmul
  rw [e1]
  clear h h8 h4 hg e1 e2 e3
  generalize 3 ^ n * (2 ^ e * w) = a at *
  generalize 4 ^ n * (2 ^ e * w) = b at *
  generalize 2 ^ e * w = m at *
  omega

/-- With the lower exit paid, the callback is one-sided. -/
theorem comparison_of_paid {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (n e w k : ℕ) (h : 243 * k + 17 = 2 ^ (3 + 2 * n + e) * w)
    (hpaid : P (1 + 3 ^ n * 2 ^ e * w) ↔ P 1) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔
      (P 1 ↔ P (3 ^ (5 + 2 * n + e) * w - 1)) := by
  rw [TriplingProfile214TowerSlice.comparison_iff hp n e w k h, hpaid]

end CollatzConjecture.TriplingProfile214TowerPaid
