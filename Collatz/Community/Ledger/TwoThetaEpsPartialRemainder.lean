import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsSeries
import Collatz.Community.Ledger.TwoThetaEpsTsumBound

/- TwoThetaEpsPartialRemainder: exact remainder (tsum minus
shifted finite partial sum) for the two-theta eps geometric
series, a068 Below consumer. Arithmetic only;
cylinder/delta/Below/cap identification NOT claimed.
Note: delegated import TwoThetaEpsPartialClosed was not on
the server at drafting, so this imports landed
TwoThetaEpsSeries directly and proves the partial closed
form inline. -/

namespace TwoThetaEpsPartialRemainder

theorem geom_partial_shift_closed {p : ℝ} (hp1 : p < 1)
    (k N : ℕ) :
    ∑ i ∈ Finset.range N, p ^ (k + i)
      = p ^ k * (1 - p ^ N) / (1 - p) := by
  have h1 : (1 : ℝ) - p ≠ 0 := by linarith
  have hsum : ∑ i ∈ Finset.range N, p ^ (k + i)
      = p ^ k * ∑ i ∈ Finset.range N, p ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  have hp1' : p - 1 ≠ 0 := by linarith
  rw [hsum, geom_sum_eq (by linarith : p ≠ 1),
    eq_div_iff h1]
  field_simp
  ring

theorem geom_tsum_shift_eq {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k : ℕ) :
    ∑' n : ℕ, p ^ (k + n) = p ^ k / (1 - p) := by
  have h : (∑' n : ℕ, p ^ (k + n))
      = p ^ k * ∑' n : ℕ, p ^ n := by
    symm
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [pow_add]
  rw [h, geom_tsum_eq hp0 hp1]
  field_simp

theorem geom_partial_shift_remainder {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k N : ℕ) :
    (∑' n : ℕ, p ^ (k + n))
        - ∑ i ∈ Finset.range N, p ^ (k + i)
      = p ^ (k + N) / (1 - p) := by
  rw [geom_tsum_shift_eq hp0 hp1, geom_partial_shift_closed hp1]
  have h1 : (1 : ℝ) - p ≠ 0 := by linarith
  field_simp
  rw [pow_add]
  ring

theorem geom_partial_shift_remainder_pos {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k N : ℕ) :
    0 < (∑' n : ℕ, p ^ (k + n))
        - ∑ i ∈ Finset.range N, p ^ (k + i) := by
  rw [geom_partial_shift_remainder hp0 hp1]
  apply div_pos (pow_pos hp0 _)
  linarith

theorem geom_partial_shift_lt_tsum {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k N : ℕ) :
    ∑ i ∈ Finset.range N, p ^ (k + i)
      < ∑' n : ℕ, p ^ (k + n) := by
  have h := geom_partial_shift_remainder_pos hp0 hp1 k N
  linarith

theorem geom_partial_shift_add_remainder {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k N : ℕ) :
    (∑ i ∈ Finset.range N, p ^ (k + i))
        + p ^ (k + N) / (1 - p)
      = ∑' n : ℕ, p ^ (k + n) := by
  have h := geom_partial_shift_remainder hp0 hp1 k N
  linarith

theorem factor_eps_43_prod_geom_partial_shift_remainder
    (k N : ℕ) :
    (∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (k + n))
        - ∑ i ∈ Finset.range N,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (k + i)
      = (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (k + N)
          / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact geom_partial_shift_remainder (mul_pos ha0 hd0)
    (prod_lt_one_of_lt_one ha0 ha1 hd0 hd1) k N

theorem factor_eps_43_prod_geom_partial_shift_remainder_pos
    (k N : ℕ) :
    0 < (∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (k + n))
        - ∑ i ∈ Finset.range N,
            (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (k + i) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_43_pos_lt_one
  exact geom_partial_shift_remainder_pos (mul_pos ha0 hd0)
    (prod_lt_one_of_lt_one ha0 ha1 hd0 hd1) k N

theorem factor_eps_116_prod_geom_partial_shift_remainder
    (k N : ℕ) :
    (∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (k + n))
        - ∑ i ∈ Finset.range N,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (k + i)
      = (fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) ^ (k + N)
          / (1 - fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact geom_partial_shift_remainder (mul_pos ha0 hd0)
    (prod_lt_one_of_lt_one ha0 ha1 hd0 hd1) k N

theorem factor_eps_116_prod_geom_partial_shift_remainder_pos
    (k N : ℕ) :
    0 < (∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (k + n))
        - ∑ i ∈ Finset.range N,
            (fAEps (11 / 6) (35 / 4)
              * fDEps (11 / 6) (35 / 4)) ^ (k + i) := by
  obtain ⟨ha0, ha1, hd0, hd1⟩ := factor_eps_116_pos_lt_one
  exact geom_partial_shift_remainder_pos (mul_pos ha0 hd0)
    (prod_lt_one_of_lt_one ha0 ha1 hd0 hd1) k N

end TwoThetaEpsPartialRemainder
