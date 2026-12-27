import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsSeries

/- Companion to TwoThetaEpsSeries: tsum positivity,
one-le-tsum, partial-sum below tsum, and one-plus-tail
form for the two-theta eps product, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-18, submit only after Series lands. -/

theorem prod_lt_one_of_lt_one {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) : a * b < 1 := by
  calc a * b < 1 * b := mul_lt_mul_of_pos_right ha1 hb0
    _ = b := one_mul b
    _ < 1 := hb1

theorem geom_one_le_tsum {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    1 ≤ ∑' n : ℕ, p ^ n := by
  rw [geom_tsum_eq hp0 hp1, ← one_div,
    le_div_iff₀ (by linarith : (0 : ℝ) < 1 - p)]
  linarith

theorem geom_tsum_pos {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    0 < ∑' n : ℕ, p ^ n :=
  lt_of_lt_of_le zero_lt_one (geom_one_le_tsum hp0 hp1)

theorem geom_partial_lt_tsum {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, p ^ i
      < ∑' k : ℕ, p ^ k := by
  rw [geom_tsum_eq hp0 hp1, ← one_div]
  exact geom_partial_lt hp0 hp1 n

theorem geom_tsum_eq_one_add {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∑' n : ℕ, p ^ n = 1 + p / (1 - p) := by
  rw [geom_tsum_eq hp0 hp1]
  field_simp
  ring

theorem prod_geom_one_le_tsum {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) :
    1 ≤ ∑' n : ℕ, (a * b) ^ n :=
  geom_one_le_tsum (mul_pos ha0 hb0)
    (prod_lt_one_of_lt_one ha0 ha1 hb0 hb1)

theorem prod_geom_partial_lt_tsum {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a * b) ^ i
      < ∑' k : ℕ, (a * b) ^ k :=
  geom_partial_lt_tsum (mul_pos ha0 hb0)
    (prod_lt_one_of_lt_one ha0 ha1 hb0 hb1) n

theorem factor_eps_43_prod_geom_one_le_tsum :
    1 ≤ ∑' n : ℕ,
      (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ n := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_geom_one_le_tsum ha0 ha1 hd0 hd1

theorem factor_eps_116_prod_geom_one_le_tsum :
    1 ≤ ∑' n : ℕ,
      (fAEps (11 / 6) (35 / 4)
        * fDEps (11 / 6) (35 / 4)) ^ n := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_geom_one_le_tsum ha0 ha1 hd0 hd1

theorem factor_eps_43_prod_geom_partial_lt_tsum
    (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ i
      < ∑' k : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ k := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact prod_geom_partial_lt_tsum ha0 ha1 hd0 hd1 n

theorem factor_eps_116_prod_geom_partial_lt_tsum
    (n : ℕ) :
    ∑ i ∈ Finset.range n,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ i
      < ∑' k : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ k := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact prod_geom_partial_lt_tsum ha0 ha1 hd0 hd1 n
