import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialRemainderBounds

/- Remainder as p^N times shifted tsum, both thetas,
a068 Below consumer. Arithmetic only; cylinder/delta/
Below/cap NOT claimed. Draft lean-e 2026-12-19,
do-not-submit until RemainderBounds lands. -/

theorem geom_partial_shift_remainder_eq_pow_mul_tsum
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k)
      = p ^ N * (∑' n : ℕ, p ^ (n + k)) := by
  have hrem : (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k)
      = p ^ (k + N) / (1 - p) := by
    have h := TwoThetaEpsPartialRemainder.geom_partial_shift_remainder
      hp0 hp1 k N
    have htsum : (∑' n : ℕ, p ^ (n + k))
        = ∑' n : ℕ, p ^ (k + n) :=
      tsum_congr fun n => by rw [add_comm]
    have hsum : ∑ n ∈ Finset.range N, p ^ (n + k)
        = ∑ i ∈ Finset.range N, p ^ (k + i) :=
      Finset.sum_congr rfl fun i _ => by rw [add_comm]
    rw [htsum, hsum]
    exact h
  have htsum2 : (∑' n : ℕ, p ^ (n + k)) = p ^ k / (1 - p) := by
    have h := TwoThetaEpsPartialRemainder.geom_tsum_shift_eq
      hp0 hp1 k
    have htsum : (∑' n : ℕ, p ^ (n + k))
        = ∑' n : ℕ, p ^ (k + n) :=
      tsum_congr fun n => by rw [add_comm]
    rw [htsum]
    exact h
  rw [hrem, htsum2, pow_add]
  ring

theorem geom_partial_shift_remainder_le_pow_mul_tsum
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k)
      ≤ p ^ N * (∑' n : ℕ, p ^ (n + k)) :=
  le_of_eq (geom_partial_shift_remainder_eq_pow_mul_tsum
    hp0 hp1 N k)

theorem geom_partial_shift_remainder_pow_mul_pos
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    0 < p ^ N * (∑' n : ℕ, p ^ (n + k)) := by
  rw [← geom_partial_shift_remainder_eq_pow_mul_tsum
    hp0 hp1 N k]
  have hpos : 0 < (∑' n : ℕ, p ^ (n + k))
      - ∑ n ∈ Finset.range N, p ^ (n + k) := by
    have h := TwoThetaEpsPartialRemainder.geom_partial_shift_remainder_pos
      hp0 hp1 k N
    have htsum : (∑' n : ℕ, p ^ (n + k))
        = ∑' n : ℕ, p ^ (k + n) :=
      tsum_congr fun n => by rw [add_comm]
    have hsum : ∑ n ∈ Finset.range N, p ^ (n + k)
        = ∑ i ∈ Finset.range N, p ^ (k + i) :=
      Finset.sum_congr rfl fun i _ => by rw [add_comm]
    rw [htsum, hsum]
    exact h
  exact hpos

theorem geom_partial_shift_remainder_pow_succ
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    p ^ (N + 1) * (∑' n : ℕ, p ^ (n + k))
      = p * (p ^ N * (∑' n : ℕ, p ^ (n + k))) := by
  rw [pow_succ]; ring

theorem factor_eps_43_prod_geom_partial_shift_remainder_eq_pow_mul_tsum
    (N k : ℕ) :
    (∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
        - ∑ n ∈ Finset.range N,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ N
        * (∑' n : ℕ,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_remainder_eq_pow_mul_tsum
    hp0 hp1 N k

theorem factor_eps_116_prod_geom_partial_shift_remainder_eq_pow_mul_tsum
    (N k : ℕ) :
    (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
        - ∑ n ∈ Finset.range N,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      = (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ N
        * (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_remainder_eq_pow_mul_tsum
    hp0 hp1 N k

theorem factor_eps_43_prod_geom_partial_shift_remainder_le_pow_mul_tsum
    (N k : ℕ) :
    (∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
        - ∑ n ∈ Finset.range N,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      ≤ (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ N
        * (∑' n : ℕ,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) :=
  le_of_eq
    (factor_eps_43_prod_geom_partial_shift_remainder_eq_pow_mul_tsum
      N k)

theorem factor_eps_116_prod_geom_partial_shift_remainder_le_pow_mul_tsum
    (N k : ℕ) :
    (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
        - ∑ n ∈ Finset.range N,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      ≤ (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4)) ^ N
        * (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k)) :=
  le_of_eq
    (factor_eps_116_prod_geom_partial_shift_remainder_eq_pow_mul_tsum
      N k)
