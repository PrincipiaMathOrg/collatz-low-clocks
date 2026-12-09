import Collatz.Community.Ledger.KummerParseval

namespace CollatzConjecture.KummerEnergyScale

open scoped BigOperators

noncomputable def canonicalRoot (k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((k : ℝ)⁻¹)

theorem canonicalRoot_pos (k : ℕ) : 0 < canonicalRoot k := by
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem canonicalRoot_pow (k : ℕ) (hk : 0 < k) :
    canonicalRoot k ^ k = 2 := by
  exact Real.rpow_inv_natCast_pow (by norm_num) hk.ne'

theorem canonicalRoot_pow_even (k r : ℕ) :
    canonicalRoot k ^ (2 * r) =
      (2 : ℝ) ^ (((2 * r : ℕ) : ℝ) / (k : ℝ)) := by
  rw [canonicalRoot, ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
  congr 1
  simp only [div_eq_mul_inv]
  ring

theorem energy_canonicalRoot (k : ℕ) (R : Polynomial ℤ) :
    KummerParseval.energy k (canonicalRoot k) R =
      ∑ r ∈ Finset.range k,
        (2 : ℝ) ^ (((2 * r : ℕ) : ℝ) / (k : ℝ)) * (R.coeff r : ℝ) ^ 2 := by
  simp only [KummerParseval.energy, canonicalRoot_pow_even]

theorem half_power_sq (k : ℕ) {E : ℝ} (hE : 0 < E) :
    (E ^ ((k : ℝ) / 2)) ^ 2 = E ^ k := by
  calc
    _ = E ^ (((k : ℝ) / 2) * (2 : ℝ)) :=
      (Real.rpow_mul_natCast hE.le _ 2).symm
    _ = E ^ (k : ℝ) := by congr 1; ring
    _ = E ^ k := Real.rpow_natCast E k

theorem sqrt_pow_eq_half_power (k : ℕ) {E : ℝ} (hE : 0 < E) :
    Real.sqrt (E ^ k) = E ^ ((k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul hE.le k (1 / (2 : ℝ))]
  congr 1
  ring

theorem sq_bound_iff_div_le (k : ℕ) {D b E : ℝ}
    (hD : 0 ≤ D) (hb : 0 < b) (hE : 0 < E) :
    D ^ 2 ≤ b ^ 2 * E ^ k ↔ D / E ^ ((k : ℝ) / 2) ≤ b := by
  have hp : 0 < E ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hE _
  have hs := half_power_sq k hE
  calc
    D ^ 2 ≤ b ^ 2 * E ^ k ↔
        D ^ 2 ≤ (b * E ^ ((k : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, hs]
    _ ↔ D ≤ b * E ^ ((k : ℝ) / 2) :=
      sq_le_sq₀ hD (mul_nonneg hb.le hp.le)
    _ ↔ D / E ^ ((k : ℝ) / 2) ≤ b := (div_le_iff₀ hp).symm

end CollatzConjecture.KummerEnergyScale
