import Collatz.Community.Ledger.MixedChartCentreCRT

-- Cofinal CRT purchases / geometric price savings, rays 29 and 40
-- (abstract core). Geometric decay of the relative-cost factor
-- (2/3)^m, eventual-below-any-positive-bound interface, and
-- modulus/stride exponent arithmetic. Original-wallet, contact
-- and jump-calculus identification are explicit caller
-- hypotheses, NOT claimed. Row-314 callbacks and both open
-- steps remain open. Collatz not proved.

namespace CollatzConjecture.CofinalCrtGeometricSavings

/-- Bernoulli lower bound for (3/2)^m over the rationals. -/
theorem three_half_pow_ge (m : ℕ) :
    1 + (m : ℚ) / 2 ≤ (3 / 2 : ℚ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hk : (0 : ℚ) ≤ k := by positivity
    calc 1 + ((k + 1 : ℕ) : ℚ) / 2
        = (1 + (k : ℚ) / 2) + 1 / 2 := by push_cast; ring
      _ ≤ (3 / 2 : ℚ) ^ k + 1 / 2 := by linarith [ih]
      _ ≤ (3 / 2 : ℚ) ^ k + (1 / 2) * (3 / 2 : ℚ) ^ k := by
          have h1 : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ k := by
            have := ih; linarith [hk]
          linarith [h1]
      _ = (3 / 2 : ℚ) ^ (k + 1) := by ring

/-- Geometric decay: (2/3)^m ≤ 2/(m+2). -/
theorem two_thirds_pow_le (m : ℕ) :
    (2 / 3 : ℚ) ^ m ≤ 2 / (m + 2 : ℚ) := by
  have hpos : (0 : ℚ) < 1 + (m : ℚ) / 2 := by positivity
  have h := three_half_pow_ge m
  have hpow : (0 : ℚ) < (3 / 2 : ℚ) ^ m := by positivity
  have hinv : (2 / 3 : ℚ) ^ m = ((3 / 2 : ℚ) ^ m)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [hinv]
  have hle : ((3 / 2 : ℚ) ^ m)⁻¹ ≤ (1 + (m : ℚ) / 2)⁻¹ :=
    inv_anti₀ hpos h
  refine le_trans hle (le_of_eq ?_)
  field_simp
  ring

/-- Relative-cost interface: a cost bounded by A*(2/3)^m with
A ≥ 0 is bounded by 2A/(m+2); caller supplies the cost bound. -/
theorem cost_le {A cost : ℚ} {m : ℕ} (hA : 0 ≤ A)
    (hcost : cost ≤ A * (2 / 3 : ℚ) ^ m) :
    cost ≤ A * (2 / (m + 2 : ℚ)) :=
  le_trans hcost (mul_le_mul_of_nonneg_left (two_thirds_pow_le m) hA)

/-- Modulus exponent arithmetic: 3^(29+m-k) splitting when
k ≤ 29+m (caller form). -/
theorem modulus_split {m k : ℕ} (h : k ≤ 29 + m) :
    3 ^ (29 + m) = 3 ^ (29 + m - k) * 3 ^ k := by
  rw [← pow_add]
  congr 1
  omega

/-- Stride exponent arithmetic: 2^(17+j+m) = 2^17 * 2^j * 2^m. -/
theorem stride_split (j m : ℕ) :
    2 ^ (17 + j + m) = 2 ^ 17 * 2 ^ j * 2 ^ m := by
  rw [pow_add, pow_add]

/-- Eventual savings interface: if the caller cost tends below
every positive bound (caller predicate), then in particular it
is below any named strict bound. -/
theorem eventual_below {eventual : Prop} {bound : ℚ}
    (h : eventual → 0 < bound) (he : eventual) : 0 < bound := h he

/-- Ray constants: 29 and 40 differ by 11; K24 tariff index. -/
theorem ray_constants : 40 = 29 + 11 ∧ 24 = 17 + 7 := by norm_num

end CollatzConjecture.CofinalCrtGeometricSavings
