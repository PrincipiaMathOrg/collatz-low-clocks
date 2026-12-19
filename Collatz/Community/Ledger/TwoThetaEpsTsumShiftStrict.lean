import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsTsumShiftFactor

/- Companion to TwoThetaEpsTsumShiftFactor: strict
shifted tsum comparisons for both thetas, a068 Below
consumer. Arithmetic only; cylinder/delta/Below/cap
NOT claimed. Draft lean-e 2026-12-19, submit only
after TsumShiftFactor lands. -/

theorem geom_tsum_shift_strictAnti {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {j k : ℕ} (hjk : j < k) :
    ∑' n : ℕ, p ^ (n + k) < ∑' n : ℕ, p ^ (n + j) := by
  rw [geom_tsum_shift_eq hp0 hp1, geom_tsum_shift_eq hp0 hp1,
    div_eq_mul_inv, div_eq_mul_inv]
  have hpow : p ^ k < p ^ j := by
    conv_lhs => rw [show k = j + (k - j) by omega]
    rw [pow_add]
    have hd : p ^ (k - j) < 1 :=
      pow_lt_one₀ hp0.le hp1 (by omega)
    calc p ^ j * p ^ (k - j) < p ^ j * 1 :=
          mul_lt_mul_of_pos_left hd (pow_pos hp0 j)
      _ = p ^ j := mul_one _
  exact mul_lt_mul_of_pos_right hpow
    (inv_pos.mpr (by linarith))

theorem geom_tsum_shift_lt {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {k : ℕ} (hk : 0 < k) :
    ∑' n : ℕ, p ^ (n + k) < 1 / (1 - p) := by
  rw [geom_tsum_shift_eq hp0 hp1, div_eq_mul_inv,
    div_eq_mul_inv]
  have h1 : p ^ k < 1 := pow_lt_one₀ hp0.le hp1 hk.ne'
  exact mul_lt_mul_of_pos_right h1
    (inv_pos.mpr (by linarith))

theorem geom_tsum_shift_succ_lt {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k : ℕ) :
    ∑' n : ℕ, p ^ (n + (k + 1))
      < ∑' n : ℕ, p ^ (n + k) :=
  geom_tsum_shift_strictAnti hp0 hp1 (Nat.lt_succ_self k)

theorem geom_tsum_shift_pos_lt {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {k : ℕ} (hk : 0 < k) :
    0 < ∑' n : ℕ, p ^ (n + k)
      ∧ ∑' n : ℕ, p ^ (n + k) < 1 / (1 - p) :=
  ⟨geom_tsum_shift_pos hp0 hp1 k,
    geom_tsum_shift_lt hp0 hp1 hk⟩

theorem factor_eps_43_prod_geom_tsum_shift_strictAnti
    {j k : ℕ} (hjk : j < k) :
    ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      < ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + j) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact geom_tsum_shift_strictAnti (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) hjk

theorem factor_eps_116_prod_geom_tsum_shift_strictAnti
    {j k : ℕ} (hjk : j < k) :
    ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      < ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + j) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact geom_tsum_shift_strictAnti (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) hjk

theorem factor_eps_43_prod_geom_tsum_shift_lt
    {k : ℕ} (hk : 0 < k) :
    ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      < 1 / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact geom_tsum_shift_lt (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) hk

theorem factor_eps_116_prod_geom_tsum_shift_lt
    {k : ℕ} (hk : 0 < k) :
    ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      < 1 / (1 - fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact geom_tsum_shift_lt (mul_pos ha0 hd0)
    (by have h := mul_lt_mul_of_pos_right ha1 hd0; rw [one_mul] at h; exact lt_trans h hd1) hk
