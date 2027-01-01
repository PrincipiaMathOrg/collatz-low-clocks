import Mathlib

/-!
# Odd-word integrality forces a 2-adically integral chart

Lemma 1 of note n-8ceae3060a. A chart `H(x) = q*x + k` (rational slope and
intercept) that sends two odd points at 2-adic distance exactly 1/2
(`x - y = 2*t` with `t` odd) to odd integers has 2-adically integral slope and
intercept: `q*t` and `k*t` are integers, with `t` odd. So `v₂(q) ≥ 0` and
`v₂(k) ≥ 0` (or they vanish).
-/

namespace Collatz.Community.Ledger.ChartSlopeValuation

/-- The slope times the odd half-difference is an integer, and so is the
intercept times it. -/
theorem slope_intercept_integral {q k : ℚ} {x y a b t : ℤ}
    (hxy : x - y = 2 * t) (ha : q * x + k = a) (hb : q * y + k = b)
    (hao : Odd a) (hbo : Odd b) :
    ∃ n m : ℤ, q * t = n ∧ k * t = m := by
  obtain ⟨c, hc⟩ := Odd.sub_odd hao hbo
  have h2 : ((x : ℚ) - y) = 2 * t := by exact_mod_cast hxy
  have h3 : ((a : ℚ) - b) = c + c := by exact_mod_cast hc
  have hq : q * t = c := by
    have h1 : q * ((x : ℚ) - y) = a - b := by linarith
    rw [h2, h3] at h1
    linarith
  refine ⟨c, a * t - c * x, hq, ?_⟩
  have hk : k = a - q * x := by linarith
  rw [hk]
  push_cast
  have : q * (x : ℚ) * t = (c : ℚ) * x := by rw [mul_right_comm, hq]
  linarith

/-- The 2-adic form: if moreover `t` is odd and `q ≠ 0`, the slope has
nonnegative 2-adic valuation. -/
theorem padicValRat_slope_nonneg {q k : ℚ} {x y a b t : ℤ}
    (hxy : x - y = 2 * t) (ht : Odd t) (ha : q * x + k = a) (hb : q * y + k = b)
    (hao : Odd a) (hbo : Odd b) (hq : q ≠ 0) :
    0 ≤ padicValRat 2 q := by
  obtain ⟨n, m, hn, -⟩ := slope_intercept_integral hxy ha hb hao hbo
  have ht0 : (t : ℚ) ≠ 0 := by
    have : t ≠ 0 := fun h => by rw [h] at ht; exact (by decide : ¬Odd (0:ℤ)) ht
    exact_mod_cast this
  have hn0 : (n : ℚ) ≠ 0 := by rw [← hn]; exact mul_ne_zero hq ht0
  have hqe : q = (n : ℚ) / t := by field_simp; linarith [hn]
  rw [hqe, padicValRat.div (by exact_mod_cast hn0) ht0]
  have hvt : padicValRat 2 (t : ℚ) = 0 := by
    rw [padicValRat.of_int]
    have : ¬ (2 : ℤ) ∣ t := by
      rintro ⟨r, hr⟩; obtain ⟨s, hs⟩ := ht; omega
    simp [padicValInt.eq_zero_of_not_dvd this]
  have hvn : 0 ≤ padicValRat 2 (n : ℚ) := by
    rw [padicValRat.of_int]; exact_mod_cast Nat.zero_le _
  linarith

#print axioms slope_intercept_integral
#print axioms padicValRat_slope_nonneg

end Collatz.Community.Ledger.ChartSlopeValuation
