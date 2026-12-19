import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsTsumShift

/- Companion to TwoThetaEpsTsumShift: factor-level
shifted tsum positivity, bound, antitonicity and decay
for both thetas, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap NOT claimed. Draft lean-e
2026-12-19, submit only after TsumShift lands. -/

theorem factor_eps_43_prod_geom_tsum_shift_pos (k : ℕ) :
    0 < ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact geom_tsum_shift_pos (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) k

theorem factor_eps_116_prod_geom_tsum_shift_pos (k : ℕ) :
    0 < ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact geom_tsum_shift_pos (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) k

theorem factor_eps_43_prod_geom_tsum_shift_le (k : ℕ) :
    ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      ≤ 1 / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact geom_tsum_shift_le (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) k

theorem factor_eps_116_prod_geom_tsum_shift_le (k : ℕ) :
    ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      ≤ 1 / (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact geom_tsum_shift_le (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) k

theorem factor_eps_43_prod_geom_tsum_shift_antitone
    {j k : ℕ} (hjk : j ≤ k) :
    ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      ≤ ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + j) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact geom_tsum_shift_antitone (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) hjk

theorem factor_eps_116_prod_geom_tsum_shift_antitone
    {j k : ℕ} (hjk : j ≤ k) :
    ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      ≤ ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + j) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact geom_tsum_shift_antitone (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) hjk

theorem factor_eps_43_prod_geom_tsum_shift_tendsto_zero :
    Filter.Tendsto
      (fun k : ℕ => ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      Filter.atTop (nhds 0) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact geom_tsum_shift_tendsto_zero (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1)

theorem factor_eps_116_prod_geom_tsum_shift_tendsto_zero :
    Filter.Tendsto
      (fun k : ℕ => ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      Filter.atTop (nhds 0) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact geom_tsum_shift_tendsto_zero (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1)
