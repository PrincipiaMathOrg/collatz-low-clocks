import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPos

/- Companion to TwoThetaEpsPos (lean-49d6412e933e): product and
power packaging of the two theta factors for the a068 Below
consumer. Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-18, submit only after 49d6 lands. -/

theorem factor_eps_43_prod_pos_lt_one :
    0 < fAEps (4 / 3) 5 * fDEps (4 / 3) 5
      ∧ fAEps (4 / 3) 5 * fDEps (4 / 3) 5 < 1 := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  constructor
  · exact mul_pos ha0 hd0
  · calc fAEps (4 / 3) 5 * fDEps (4 / 3) 5
        < 1 * fDEps (4 / 3) 5 :=
          mul_lt_mul_of_pos_right ha1 hd0
      _ = fDEps (4 / 3) 5 := one_mul _
      _ < 1 := hd1

theorem factor_eps_116_prod_pos_lt_one :
    0 < fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)
      ∧ fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4) < 1 := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  constructor
  · exact mul_pos ha0 hd0
  · calc fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)
        < 1 * fDEps (11 / 6) (35 / 4) :=
          mul_lt_mul_of_pos_right ha1 hd0
      _ = fDEps (11 / 6) (35 / 4) := one_mul _
      _ < 1 := hd1

theorem prod_pow_lt_one {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) {n : ℕ} (hn : 0 < n) :
    0 < (a * b) ^ n ∧ (a * b) ^ n < 1 := by
  have h0 : 0 < a * b := mul_pos ha0 hb0
  have h1 : a * b < 1 := by
    calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1
  exact ⟨pow_pos h0 n, pow_lt_one₀ h0.le h1 hn.ne'⟩

theorem factor_eps_43_prod_pow_lt_one {n : ℕ} (hn : 0 < n) :
    0 < (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ n
      ∧ (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ n < 1 := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_pow_lt_one ha0 ha1 hd0 hd1 hn

theorem factor_eps_116_prod_pow_lt_one {n : ℕ} (hn : 0 < n) :
    0 < (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ n
      ∧ (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ n
        < 1 := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_pow_lt_one ha0 ha1 hd0 hd1 hn

theorem prod_pow_tendsto_zero {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    Filter.Tendsto (fun n : ℕ => (a * b) ^ n) Filter.atTop
      (nhds 0) := by
  have h0 : 0 < a * b := mul_pos ha0 hb0
  have h1 : a * b < 1 := by
    calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
      _ = b := one_mul b
      _ < 1 := hb1
  exact tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1

theorem factor_eps_43_prod_pow_tendsto_zero :
    Filter.Tendsto
      (fun n : ℕ => (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ n)
      Filter.atTop (nhds 0) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_pow_tendsto_zero ha0 ha1 hd0 hd1

theorem factor_eps_116_prod_pow_tendsto_zero :
    Filter.Tendsto
      (fun n : ℕ =>
        (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ n)
      Filter.atTop (nhds 0) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_pow_tendsto_zero ha0 ha1 hd0 hd1
