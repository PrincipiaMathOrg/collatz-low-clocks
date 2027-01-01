import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialScaledDist

/- Scaled shifted tsum affine/convex: affine and convex combinations,
midpoint and convex max bound commute with positive geometric tail factor,
generic and both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed. -/

theorem geom_partial_shift_scaled_tsum_affine_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (t c d : ℝ) :
    (∑' n : ℕ, (t * c + (1 - t) * d) * p ^ (n + k)) =
      t * (∑' n : ℕ, c * p ^ (n + k)) + (1 - t) * (∑' n : ℕ, d * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k (t * c + (1 - t) * d),
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  ring

theorem geom_partial_shift_scaled_tsum_convex_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {t : ℝ}
    (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1) (c d : ℝ) :
    (∑' n : ℕ, (t * c + (1 - t) * d) * p ^ (n + k)) =
      t * (∑' n : ℕ, c * p ^ (n + k)) + (1 - t) * (∑' n : ℕ, d * p ^ (n + k)) :=
  geom_partial_shift_scaled_tsum_affine_eq hp0 hp1 k t c d

theorem geom_partial_shift_scaled_tsum_midpoint_eq
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, ((c + d) / 2) * p ^ (n + k)) =
      ((∑' n : ℕ, c * p ^ (n + k)) + (∑' n : ℕ, d * p ^ (n + k))) / 2 := by
  rw [geom_partial_shift_scaled_tsum_eq hp0 hp1 k ((c + d) / 2),
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k c,
    geom_partial_shift_scaled_tsum_eq hp0 hp1 k d]
  ring

theorem geom_partial_shift_scaled_tsum_convex_le_max
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c d : ℝ) :
    (∑' n : ℕ, (t * c + (1 - t) * d) * p ^ (n + k)) ≤
      max (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) := by
  rw [geom_partial_shift_scaled_tsum_convex_eq hp0 hp1 k ht0 ht1 c d]
  have h1 : t * (∑' n : ℕ, c * p ^ (n + k)) ≤
      t * max (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) ht0
  have h2 : (1 - t) * (∑' n : ℕ, d * p ^ (n + k)) ≤
      (1 - t) * max (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  calc t * (∑' n : ℕ, c * p ^ (n + k)) + (1 - t) * (∑' n : ℕ, d * p ^ (n + k))
      ≤ t * max (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) +
        (1 - t) * max (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) :=
        add_le_add h1 h2
    _ = max (∑' n : ℕ, c * p ^ (n + k)) (∑' n : ℕ, d * p ^ (n + k)) := by ring


theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_affine_eq
    (k : ℕ) (t c d : ℝ) :
    (∑' n : ℕ, (t * c + (1 - t) * d) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) =
      t * (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) + (1 - t) * (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_affine_eq hp0 hp1 k t c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_convex_eq
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c d : ℝ) :
    (∑' n : ℕ, (t * c + (1 - t) * d) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) =
      t * (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) + (1 - t) * (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_convex_eq hp0 hp1 k ht0 ht1 c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_midpoint_eq
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, ((c + d) / 2) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) =
      ((∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) + (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))) / 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_midpoint_eq hp0 hp1 k c d

theorem factor_eps_43_prod_geom_partial_shift_scaled_tsum_convex_le_max
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c d : ℝ) :
    (∑' n : ℕ, (t * c + (1 - t) * d) * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) ≤
      max (∑' n : ℕ, c * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) (∑' n : ℕ, d * (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_convex_le_max hp0 hp1 k ht0 ht1 c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_affine_eq
    (k : ℕ) (t c d : ℝ) :
    (∑' n : ℕ, (t * c + (1 - t) * d) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) =
      t * (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) + (1 - t) * (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_affine_eq hp0 hp1 k t c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_convex_eq
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c d : ℝ) :
    (∑' n : ℕ, (t * c + (1 - t) * d) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) =
      t * (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) + (1 - t) * (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_convex_eq hp0 hp1 k ht0 ht1 c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_midpoint_eq
    (k : ℕ) (c d : ℝ) :
    (∑' n : ℕ, ((c + d) / 2) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) =
      ((∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) + (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k))) / 2 := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_midpoint_eq hp0 hp1 k c d

theorem factor_eps_116_prod_geom_partial_shift_scaled_tsum_convex_le_max
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (c d : ℝ) :
    (∑' n : ℕ, (t * c + (1 - t) * d) * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) ≤
      max (∑' n : ℕ, c * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) (∑' n : ℕ, d * (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_scaled_tsum_convex_le_max hp0 hp1 k ht0 ht1 c d
