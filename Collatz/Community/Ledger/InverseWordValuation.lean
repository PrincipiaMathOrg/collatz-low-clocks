import Mathlib

/-! Inverse word depth / centre valuation (lean-9dd287c5c4bf).

Abstract interface: scale condition `x > 202t`, depth bound
`D ≤ 30`, and centre valuation bound `n ≤ v3(Y - c)` from
`3^n ∣ Y - c` with `Y ≠ c`, where `v3` is the exponent of `3`
in the prime factorization.  Concrete inverse-word identification
and callback conclusions remain unproved inputs. -/

namespace InverseWordValuation

/-- 3-adic valuation via prime factorization exponent. -/
def v3 (m : ℕ) : ℕ := m.factorization 3

/-- If `3^n` divides a nonzero `m`, then `n ≤ v3(m)`. -/
theorem le_v3_of_pow_dvd {n m : ℕ} (hm : m ≠ 0) (h : 3 ^ n ∣ m) :
    n ≤ v3 m := by
  unfold v3
  have hle : (3 ^ n).factorization ≤ m.factorization :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero n (by norm_num)) hm).mpr h
  have h3 : Nat.Prime 3 := by norm_num
  have hfact : (3 ^ n).factorization 3 = n := by
    rw [Nat.factorization_pow, h3.factorization]
    simp
  have := hle 3
  rwa [hfact] at this

/-- Centre form: `3^n ∣ Y - c` and `Y ≠ c` give `n ≤ v3(Y - c)`
    (natural subtraction; the divisibility hypothesis is the
    interface supplied by the inverse word). -/
theorem le_v3_center {n Y c : ℕ} (hcY : c ≤ Y) (hYc : Y ≠ c)
    (h : 3 ^ n ∣ Y - c) :
    n ≤ v3 (Y - c) := by
  apply le_v3_of_pow_dvd _ h
  intro hzero
  apply hYc
  omega

/-- Scale/depth interface: `x > 202t` and `D ≤ 30` together
    bound the depth-to-scale ratio in the stated form. -/
theorem depth_scale {x t D : ℕ} (hx : 202 * t < x) (hD : D ≤ 30) :
    D ≤ 30 ∧ 202 * t < x ∧ D * t ≤ 30 * t :=
  ⟨hD, hx, Nat.mul_le_mul_right t hD⟩

theorem x_gt_of_scale {x t : ℕ} (hx : 202 * t < x) (ht : 0 < t) :
    t < x := by omega

/-- Combined inverse-word certificate interface. -/
theorem certificate {x t D n Y c : ℕ}
    (hx : 202 * t < x) (hD : D ≤ 30)
    (hcY : c ≤ Y) (hYc : Y ≠ c) (h : 3 ^ n ∣ Y - c) :
    202 * t < x ∧ D ≤ 30 ∧ n ≤ v3 (Y - c) :=
  ⟨hx, hD, le_v3_center hcY hYc h⟩

/-- Exact valuation sanity values. -/
theorem sanity : v3 27 = 3 ∧ v3 54 = 3 ∧ v3 28 = 0 := by
  norm_num [v3, Nat.factorization]

end InverseWordValuation
