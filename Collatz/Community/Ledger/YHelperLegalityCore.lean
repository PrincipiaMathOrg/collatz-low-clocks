import Collatz.Community.Ledger.ReturnPairCore

/- New Y helper candidate legality: exact arithmetic core.
   f(t) = 8735355330622534450 + 5188146770730811392 t against ray-29
   buyer B(t) = 5004055690642 + 2972033482752 t, Y(t) = 1956916415 + 3^19 t.
   NOT established here: Ticket legality, Interior receipt (Low/Raised
   unfolding), the depth-62/X18 join in the four-deletion book, or
   exclusion from the original supplier list. Collatz is not proved. -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

namespace CollatzConjecture.YHelperLegalityCore

open CollatzConjecture.ReturnPairCore (Tz)

/-- Helper candidate affine form. -/
def f (t : ℕ) : ℕ := 8735355330622534450 + 5188146770730811392 * t

/-- Ray-29 buyer affine form. -/
def B (t : ℕ) : ℕ := 5004055690642 + 2972033482752 * t

/-- Joined address affine form. -/
def Y (t : ℕ) : ℕ := 1956916415 + 3 ^ 19 * t

/-- Price bound at t = 0: f(0) < 2^30 * B(0). -/
theorem price_bound_zero : f 0 < 2 ^ 30 * B 0 := by
  unfold f B; norm_num

/-- Slope bound: slope_f ≤ 2^30 * slope_B. -/
theorem slope_bound : 5188146770730811392 ≤ 2 ^ 30 * 2972033482752 := by norm_num

/-- Price bound at every t: f(t) < 2^30 * B(t). -/
theorem price_bound_all (t : ℕ) : f t < 2 ^ 30 * B t := by
  unfold f B
  have h1 : 8735355330622534450 < 2 ^ 30 * 5004055690642 := by norm_num
  have h2 : 5188146770730811392 * t ≤ (2 ^ 30 * 2972033482752) * t :=
    Nat.mul_le_mul_right t slope_bound
  have h3 : 2 ^ 30 * (5004055690642 + 2972033482752 * t)
      = 2 ^ 30 * 5004055690642 + (2 ^ 30 * 2972033482752) * t := by ring
  omega

/-- Congruences: f and B are both 1 mod 9 at every t (slopes 0 mod 9),
    so 9 ∣ f(t) - B(t) in integers; stated as f(t) % 9 = B(t) % 9. -/
theorem mod_nine (t : ℕ) : f t % 9 = 1 ∧ B t % 9 = 1 ∧ Y t % 9 = 2 := by
  have h19 : 3 ^ 19 = 1162261467 := by norm_num
  unfold f B Y
  rw [h19]
  refine ⟨by omega, by omega, by omega⟩

/-- f(t) is even at every t; B(t) is even at every t. -/
theorem even_all (t : ℕ) : f t % 2 = 0 ∧ B t % 2 = 0 := by
  unfold f B
  constructor <;> omega

/-- Residues mod 1024 are t-independent (slopes divisible by 1024):
    f(t) % 1024 = 818, B(t) % 1024 = 402. -/
theorem mod_1024 (t : ℕ) : f t % 1024 = 818 ∧ B t % 1024 = 402 := by
  unfold f B
  constructor <;> omega

/-- Port iterate values for the stated port 217435100 under the integer
    shortcut map: gate-10 value and depth-17 value. -/
theorem port_iterates :
    Tz^[10] 217435100 = 51598370 ∧ Tz^[17] 217435100 = 10884032 := by
  decide

end CollatzConjecture.YHelperLegalityCore
