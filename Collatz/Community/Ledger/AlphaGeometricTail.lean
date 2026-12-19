import Mathlib

/-!
Geometric tail for the weights `α j = (1/4) * (3/4)^j` (so `α (j-1)` is
the `α_j = (1/4)(3/4)^(j-1)` of the orbit-sum notes, `j ≥ 1`):
the tail from `J` sums to exactly `(3/4)^J`, finite partial tails are
bounded by it, and each term is at most `(3/4)^j`.  Standalone tail
bookkeeping for the G2 orbit-sum bound; the `(m,k)`-term bound and the
`a / 2^m` identity are not formalized here.
-/

namespace AlphaGeometricTail

/-- The geometric weights. -/
noncomputable def alpha (j : ℕ) : ℝ := (1 / 4) * (3 / 4) ^ j

theorem alpha_pos (j : ℕ) : 0 < alpha j := by
  unfold alpha; positivity

theorem alpha_le_pow (j : ℕ) : alpha j ≤ (3 / 4) ^ j := by
  unfold alpha
  have h : (0:ℝ) ≤ (3 / 4) ^ j := by positivity
  linarith

/-- Exact tail sum: `∑' k, α (J + k) = (3/4)^J`. -/
theorem tsum_alpha_tail (J : ℕ) :
    (∑' k : ℕ, alpha (J + k)) = (3 / 4) ^ J := by
  have hgeom : (∑' k : ℕ, (3 / 4 : ℝ) ^ k) = 4 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hterm : ∀ k : ℕ, alpha (J + k) = ((1 / 4) * (3 / 4) ^ J) * (3 / 4) ^ k := by
    intro k
    unfold alpha
    rw [pow_add]
    ring
  have : (∑' k : ℕ, alpha (J + k))
      = (1 / 4) * (3 / 4) ^ J * (∑' k : ℕ, (3 / 4 : ℝ) ^ k) := by
    rw [tsum_congr hterm, tsum_mul_left]
  rw [this, hgeom]
  ring

/-- Finite partial tail bound. -/
theorem sum_alpha_tail_le (J n : ℕ) :
    (∑ k ∈ Finset.range n, alpha (J + k)) ≤ (3 / 4) ^ J := by
  rw [← tsum_alpha_tail J]
  apply Summable.sum_le_tsum
  · intro k _
    exact le_of_lt (alpha_pos _)
  · -- summability of the tail
    have h : Summable (fun k : ℕ => (3 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 : Summable (fun k : ℕ => (((1:ℝ) / 4) * (3 / 4) ^ J) * (3 / 4) ^ k) :=
      h.mul_left ((1 / 4) * (3 / 4) ^ J)
    apply h2.congr
    intro k
    unfold alpha
    rw [pow_add]
    ring

/-- Total mass: `∑' j, α j = 1`. -/
theorem tsum_alpha : (∑' j : ℕ, alpha j) = 1 := by
  have h := tsum_alpha_tail 0
  simpa using h

end AlphaGeometricTail
