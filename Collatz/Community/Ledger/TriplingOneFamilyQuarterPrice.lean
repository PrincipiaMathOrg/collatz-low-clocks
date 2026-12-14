import Mathlib

namespace CollatzConjecture.TriplingOneFamilyQuarterPrice

set_option maxHeartbeats 6000000

private theorem scale_above (a t C : ℕ) (lo : t ≤ a)
    (base : C * 2^t < 3^(t+2)) : C * 2^a < 3^(a+2) := by
  induction a, lo using Nat.le_induction with
  | base => exact base
  | succ a _ ih =>
    rw [show (a+1+2) = (a+2)+1 by omega, pow_succ (3:ℕ), pow_succ (2:ℕ), ← Nat.mul_assoc]
    omega

private theorem scale_below (a t C : ℕ) (lo : a ≤ t)
    (base : 3^(t+2) < C*2^t) : 3^(a+2) < C*2^a := by
  induction t, lo using Nat.le_induction with
  | base => exact base
  | succ t _ ih =>
    apply ih
    rw [show t+1+2=(t+2)+1 by omega, pow_succ (3:ℕ),pow_succ (2:ℕ),←Nat.mul_assoc] at base
    omega

/-- At original price B, exact affordability of the largest of the three off-profile helpers. -/
theorem four_price {a q B c : ℕ} (pos : 0<q)
    (shape : 32*B=3^(a+2)*q+5) (units : 8*c+64=81*4*(2^a*q)) :
    1769481*c < B ↔ 48 ≤ a := by
  constructor
  · intro price
    by_contra fail
    have cap : a ≤ 47 := by omega
    have sc := scale_below a 47 (4*1769481*260) cap (by decide)
    have h := Nat.mul_lt_mul_of_pos_right sc pos
    have pn : 0 < 2^a*q := by positivity
    rw [Nat.mul_assoc] at h
    omega
  · intro lo
    have bound := scale_above a 48 (4*324*1769481) lo (by decide)
    have h := Nat.mul_lt_mul_of_pos_right bound pos
    rw [Nat.mul_assoc] at h
    omega

theorem eight_price {a q B c : ℕ} (pos : 0<q)
    (shape : 32*B=3^(a+2)*q+5) (units : 8*c+64=81*8*(2^a*q)) :
    1769481*c < B ↔ 50 ≤ a := by
  constructor
  · intro price
    by_contra fail
    have cap : a ≤ 49 := by omega
    have sc := scale_below a 49 (4*1769481*584) cap (by decide)
    have h := Nat.mul_lt_mul_of_pos_right sc pos
    have pn : 0 < 2^a*q := by positivity
    rw [Nat.mul_assoc] at h
    omega
  · intro lo
    have bound := scale_above a 50 (8*324*1769481) lo (by decide)
    have h := Nat.mul_lt_mul_of_pos_right bound pos
    rw [Nat.mul_assoc] at h
    omega

end CollatzConjecture.TriplingOneFamilyQuarterPrice
