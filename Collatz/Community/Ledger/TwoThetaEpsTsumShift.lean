import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsTsumMono

/- Companion to TwoThetaEpsTsumMono: shifted geometric
tsum values and tail bounds, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-18, submit only after TsumMono lands. -/

theorem geom_tsum_shift_eq {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k : ℕ) :
    ∑' n : ℕ, p ^ (n + k) = p ^ k / (1 - p) := by
  have h : ∀ n : ℕ, p ^ (n + k) = p ^ k * p ^ n := by
    intro n; rw [pow_add]; ring
  simp_rw [h, tsum_mul_left, geom_tsum_eq hp0 hp1]
  rw [div_eq_mul_inv, mul_comm]

theorem geom_tsum_shift_pos {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k : ℕ) :
    0 < ∑' n : ℕ, p ^ (n + k) := by
  rw [geom_tsum_shift_eq hp0 hp1]
  exact div_pos (pow_pos hp0 k) (by linarith)

theorem geom_tsum_shift_le {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k : ℕ) :
    ∑' n : ℕ, p ^ (n + k) ≤ 1 / (1 - p) := by
  rw [geom_tsum_shift_eq hp0 hp1, div_eq_mul_inv,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (pow_le_one₀ hp0.le hp1.le)
    (inv_nonneg.mpr (by linarith))

theorem geom_tsum_shift_antitone {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {j k : ℕ} (hjk : j ≤ k) :
    ∑' n : ℕ, p ^ (n + k) ≤ ∑' n : ℕ, p ^ (n + j) := by
  rw [geom_tsum_shift_eq hp0 hp1, geom_tsum_shift_eq hp0 hp1,
    div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp0.le hp1.le hjk)
    (inv_nonneg.mpr (by linarith))

theorem geom_tsum_shift_succ {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k : ℕ) :
    ∑' n : ℕ, p ^ (n + (k + 1))
      = p * ∑' n : ℕ, p ^ (n + k) := by
  rw [geom_tsum_shift_eq hp0 hp1, geom_tsum_shift_eq hp0 hp1,
    pow_succ]
  ring

theorem geom_tsum_shift_tendsto_zero {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun k : ℕ => ∑' n : ℕ, p ^ (n + k))
      Filter.atTop (nhds 0) := by
  have h1 : ∀ k : ℕ, ∑' n : ℕ, p ^ (n + k)
      = (1 / (1 - p)) * p ^ k := by
    intro k
    rw [geom_tsum_shift_eq hp0 hp1]; ring
  simp_rw [h1]
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one
    hp0.le hp1
  have h3 := Filter.Tendsto.const_mul (1 / (1 - p)) h2
  simpa using h3

theorem factor_eps_43_prod_geom_tsum_shift_eq (k : ℕ) :
    ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k
        / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact geom_tsum_shift_eq (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) k

theorem factor_eps_116_prod_geom_tsum_shift_eq (k : ℕ) :
    ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      = (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ k
        / (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact geom_tsum_shift_eq (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) k
