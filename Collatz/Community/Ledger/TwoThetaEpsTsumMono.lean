import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsSeries

/- TwoThetaEpsTsumMono: tsum monotonicity in ratio and factors.
Arithmetic only; cylinder/delta/Below/cap identification NOT claimed.
Dependency TwoThetaEpsTsumBound was still queued at drafting, so this
imports the landed TwoThetaEpsSeries directly. -/

theorem geom_tsum_mono {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq1 : q < 1) :
    ∑' n : ℕ, p ^ n ≤ ∑' n : ℕ, q ^ n := by
  apply Summable.tsum_le_tsum
  · intro n
    exact pow_le_pow_left₀ hp0 hpq n
  · exact summable_geometric_of_lt_one hp0 (lt_of_le_of_lt hpq hq1)
  · exact summable_geometric_of_lt_one (le_trans hp0 hpq) hq1

theorem geom_tsum_strictMono {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p < q)
    (hq1 : q < 1) :
    ∑' n : ℕ, p ^ n < ∑' n : ℕ, q ^ n := by
  rw [tsum_geometric_of_lt_one hp0 (lt_trans hpq hq1),
    tsum_geometric_of_lt_one (le_trans hp0 hpq.le) hq1]
  apply inv_strictAnti₀
  · linarith
  · linarith

theorem prod_geom_tsum_mono_left {a b c : ℝ} (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hb1 : b < 1) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∑' n : ℕ, (a * c) ^ n ≤ ∑' n : ℕ, (b * c) ^ n := by
  apply geom_tsum_mono (mul_nonneg ha0 hc0) _ _
  · exact mul_le_mul_of_nonneg_right hab hc0
  · calc b * c ≤ b * 1 := by
          apply mul_le_mul_of_nonneg_left hc1.le
          linarith
      _ = b := mul_one b
      _ < 1 := hb1

theorem prod_geom_tsum_mono_right {a b c : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) (hb0 : 0 ≤ b) (hbc : b ≤ c) (hc1 : c < 1) :
    ∑' n : ℕ, (a * b) ^ n ≤ ∑' n : ℕ, (a * c) ^ n := by
  apply geom_tsum_mono (mul_nonneg ha0 hb0) _ _
  · exact mul_le_mul_of_nonneg_left hbc ha0
  · calc a * c ≤ 1 * c := by
          apply mul_le_mul_of_nonneg_right ha1.le
          linarith
      _ = c := one_mul c
      _ < 1 := hc1

theorem prod_geom_tsum_mono {a b c d : ℝ} (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hb1 : b < 1) (hc0 : 0 ≤ c) (hcd : c ≤ d)
    (hd1 : d < 1) :
    ∑' n : ℕ, (a * c) ^ n ≤ ∑' n : ℕ, (b * d) ^ n :=
  le_trans (prod_geom_tsum_mono_left ha0 hab hb1 hc0 (lt_of_le_of_lt hcd hd1))
    (prod_geom_tsum_mono_right (le_trans ha0 hab) hb1 hc0 hcd hd1)

theorem geom_tsum_le_of_le {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq1 : q < 1) :
    ∑' n : ℕ, p ^ n ≤ (1 - q)⁻¹ := by
  rw [← tsum_geometric_of_lt_one (le_trans hp0 hpq) hq1]
  exact geom_tsum_mono hp0 hpq hq1

theorem factor_eps_43_prod_geom_tsum_le_of_le {s : ℝ}
    (h : fAEps (4 / 3) 5 * fDEps (4 / 3) 5 ≤ s) (hs1 : s < 1) :
    ∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ n ≤ (1 - s)⁻¹ := by
  obtain ⟨ha0, -, hd0, -⟩ := factor_eps_43_pos_lt_one
  exact geom_tsum_le_of_le (mul_nonneg ha0.le hd0.le) h hs1

theorem factor_eps_116_prod_geom_tsum_le_of_le {s : ℝ}
    (h : fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4) ≤ s)
    (hs1 : s < 1) :
    ∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
        * fDEps (11 / 6) (35 / 4)) ^ n ≤ (1 - s)⁻¹ := by
  obtain ⟨ha0, -, hd0, -⟩ := factor_eps_116_pos_lt_one
  exact geom_tsum_le_of_le (mul_nonneg ha0.le hd0.le) h hs1
