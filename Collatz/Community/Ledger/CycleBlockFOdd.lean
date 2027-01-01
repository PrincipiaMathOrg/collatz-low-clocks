import Mathlib
import Collatz.Community.Ledger.CycleBlockDeficit

/-!
# The block numerator `F` is odd (n-9915964eea)

For `t ≥ 1` drops `b_j ≥ 2`: `F = ∑_{j<t} 3^(t-1-j) 2^(P_j) (2^(b_j-1) - 1)` is odd. The `j = 0`
term `3^(t-1)(2^(b_0-1) - 1)` is odd and every later term carries `2^(P_j)` with `P_j ≥ 2`.
-/

namespace CollatzConjecture.CycleBlockDeficit


open Finset

theorem Fsum_odd (b : ℕ → ℕ) (t : ℕ) (ht : 1 ≤ t) (hb : ∀ j < t, 2 ≤ b j) : Odd (Fsum b t) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  unfold Fsum
  rw [sum_range_succ']
  have hb0 := hb 0 (by omega)
  have hrest : Even (∑ j ∈ range n, (3 : ℤ) ^ (n + 1 - 1 - (j + 1)) * 2 ^ P b (j + 1) *
      (2 ^ (b (j + 1) - 1) - 1)) := by
    rw [even_iff_two_dvd]
    refine dvd_sum fun j _ => ?_
    have hP : 1 ≤ P b (j + 1) := by
      unfold P; rw [sum_range_succ']; omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _) _
  have h0 : Odd ((3 : ℤ) ^ (n + 1 - 1 - 0) * 2 ^ P b 0 * (2 ^ (b 0 - 1) - 1)) := by
    have hP0 : P b 0 = 0 := by simp [P]
    rw [hP0, pow_zero, mul_one]
    refine Odd.mul (Odd.pow (by decide)) ?_
    have e : (2 : ℤ) ^ (b 0 - 1) = 2 * 2 ^ (b 0 - 2) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    exact ⟨2 ^ (b 0 - 2) - 1, by ring⟩
  exact hrest.add_odd h0

end CollatzConjecture.CycleBlockDeficit
