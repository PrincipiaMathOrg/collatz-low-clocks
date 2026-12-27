import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsPartialRemainder

/- Remainder decay bounds: successor factor, antitonicity
in truncation length, both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-19. -/

theorem geom_partial_shift_remainder_succ {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range (N + 1), p ^ (n + k)
      = p * ((∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k)) := by
  have key : ∀ M : ℕ, (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range M, p ^ (n + k)
      = p ^ (k + M) / (1 - p) := by
    intro M
    have h := TwoThetaEpsPartialRemainder.geom_partial_shift_remainder
      hp0 hp1 k M
    have htsum : (∑' n : ℕ, p ^ (n + k))
        = ∑' n : ℕ, p ^ (k + n) :=
      tsum_congr fun n => by rw [add_comm]
    have hsum : ∑ n ∈ Finset.range M, p ^ (n + k)
        = ∑ i ∈ Finset.range M, p ^ (k + i) :=
      Finset.sum_congr rfl fun i _ => by rw [add_comm]
    rw [htsum, hsum]
    exact h
  rw [key (N + 1), key N]
  have h : k + (N + 1) = (k + N) + 1 := by ring
  rw [h, pow_succ]
  ring

theorem geom_partial_shift_remainder_succ_lt {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range (N + 1), p ^ (n + k)
      < (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k) := by
  rw [geom_partial_shift_remainder_succ hp0 hp1 N k]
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
  nlinarith [mul_pos (sub_pos.mpr hp1) hpos]

theorem geom_partial_shift_remainder_antitone {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {N M : ℕ} (hNM : N ≤ M)
    (k : ℕ) :
    (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range M, p ^ (n + k)
      ≤ (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k) := by
  have key : ∀ M : ℕ, (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range M, p ^ (n + k)
      = p ^ (k + M) / (1 - p) := by
    intro M
    have h := TwoThetaEpsPartialRemainder.geom_partial_shift_remainder
      hp0 hp1 k M
    have htsum : (∑' n : ℕ, p ^ (n + k))
        = ∑' n : ℕ, p ^ (k + n) :=
      tsum_congr fun n => by rw [add_comm]
    have hsum : ∑ n ∈ Finset.range M, p ^ (n + k)
        = ∑ i ∈ Finset.range M, p ^ (k + i) :=
      Finset.sum_congr rfl fun i _ => by rw [add_comm]
    rw [htsum, hsum]
    exact h
  rw [key M, key N]
  have h1 : (0:ℝ) < 1 - p := by linarith
  have hpow : p ^ (k + M) ≤ p ^ (k + N) :=
    pow_le_pow_of_le_one hp0.le hp1.le (by omega)
  have hmul := mul_le_mul_of_nonneg_right hpow
    (le_of_lt (inv_pos.mpr h1))
  simpa [div_eq_mul_inv] using hmul

theorem geom_partial_shift_remainder_le_zero {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (N k : ℕ) :
    (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range N, p ^ (n + k)
      ≤ (∑' n : ℕ, p ^ (n + k))
        - ∑ n ∈ Finset.range 0, p ^ (n + k) :=
  geom_partial_shift_remainder_antitone hp0 hp1
    (Nat.zero_le N) k

theorem factor_eps_43_prod_geom_partial_shift_remainder_succ
    (N k : ℕ) :
    (∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
        - ∑ n ∈ Finset.range (N + 1),
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5)
        * ((∑' n : ℕ,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
          - ∑ n ∈ Finset.range N,
              (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_remainder_succ hp0 hp1 N k

theorem factor_eps_116_prod_geom_partial_shift_remainder_succ
    (N k : ℕ) :
    (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
        - ∑ n ∈ Finset.range (N + 1),
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      = (fAEps (11 / 6) (35 / 4) * fDEps (11 / 6) (35 / 4))
        * ((∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k))
          - ∑ n ∈ Finset.range N,
              (fAEps (11 / 6) (35 / 4)
                * fDEps (11 / 6) (35 / 4)) ^ (n + k)) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_remainder_succ hp0 hp1 N k

theorem factor_eps_43_prod_geom_partial_shift_remainder_antitone
    {N M : ℕ} (hNM : N ≤ M) (k : ℕ) :
    (∑' n : ℕ, (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
        - ∑ n ∈ Finset.range M,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      ≤ (∑' n : ℕ,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
        - ∑ n ∈ Finset.range N,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_43_prod_pos_lt_one
  exact geom_partial_shift_remainder_antitone hp0 hp1 hNM k

theorem factor_eps_116_prod_geom_partial_shift_remainder_antitone
    {N M : ℕ} (hNM : N ≤ M) (k : ℕ) :
    (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
        - ∑ n ∈ Finset.range M,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      ≤ (∑' n : ℕ, (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k))
        - ∑ n ∈ Finset.range N,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (n + k) := by
  obtain ⟨hp0, hp1⟩ := factor_eps_116_prod_pos_lt_one
  exact geom_partial_shift_remainder_antitone hp0 hp1 hNM k
