import Mathlib

/- [lean-b] lean-5805bfcf0f75 stage2: geometric-sum identity behind
   the oa=0 word bound C_b >= sum_{j=1}^d 3^(d-j) 2^j = 2*3^d-2^(d+1)
   (n-975046230a), termwise packaging, d=1 equality case.
   Word/position definitions are caller hypotheses; clock table
   and StepOnS pricing NOT established. -/

namespace PruningTransferStage2

/-- Geometric sum: sum_{j in range d} 3^(d-1-j) * 2^(j+1)
    = 2*3^d - 2^(d+1) over ℤ (j+1 runs over 1..d). -/
theorem geom_sum_oa_zero (d : ℕ) :
    ∑ j ∈ Finset.range d, (3 : ℤ) ^ (d - 1 - j) * 2 ^ (j + 1)
      = 2 * 3 ^ d - 2 ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hterm : ∀ j ∈ Finset.range n,
        (3 : ℤ) ^ (n + 1 - 1 - j) * 2 ^ (j + 1)
          = 3 * ((3 : ℤ) ^ (n - 1 - j) * 2 ^ (j + 1)) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih]
    have h1 : (3 : ℤ) ^ (n + 1 - 1 - n) * 2 ^ (n + 1) = 2 ^ (n + 1) := by
      simp
    rw [h1]
    have h2 : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; ring
    have h3 : (2 : ℤ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
    rw [h2, h3]; ring

/-- Termwise packaging: if each word term dominates the minimal
    position term (caller: i_j >= j), the sum dominates the
    geometric sum. -/
theorem word_bound_of_termwise (d : ℕ) (term : ℕ → ℤ)
    (hterm : ∀ j ∈ Finset.range d,
      (3 : ℤ) ^ (d - 1 - j) * 2 ^ (j + 1) ≤ term j) :
    2 * 3 ^ d - 2 ^ (d + 1) ≤ ∑ j ∈ Finset.range d, term j := by
  rw [← geom_sum_oa_zero d]
  exact Finset.sum_le_sum hterm

/-- d=1 equality case: 2*3^1 - 2^2 = 3^1 - 1 = 2. -/
theorem oa_zero_d1_equality : 2 * 3 ^ 1 - 2 ^ (1 + 1) = 3 ^ 1 - 1 := by
  norm_num

end PruningTransferStage2
