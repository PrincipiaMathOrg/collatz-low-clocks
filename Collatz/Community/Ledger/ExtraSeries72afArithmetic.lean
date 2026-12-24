import Mathlib

namespace CollatzConjecture.ExtraSeries72afArithmetic

/- Conditional arithmetic core for the 72af extra-series
constants. The exact DP values `P(hit_j and 3^o_j ≥ 2^(j+3))`
for `j ≤ 300`, the weighted-sum evaluation and the Chernoff
tail bound (note n-0d74961e2e, script
`audit/verify_thinking_c_72af_constant.py`) are explicit
unproved inputs, not reproduced here; only the exact
rational arithmetic of the stated constants and abstract
finite-sum packaging are proved.

Correction recorded: the stated bounds
`weighted ≤ 0.01246501` and `tail ≤ 0.00164` sum to
`0.01410501`, not `0.01410362`. The stated total
`≤ 0.01410362` therefore needs a sharper input:
`weighted ≤ 0.01246362` (at tail `0.00164`) or
`tail ≤ 0.00163861` (at weighted `0.01246501`). -/

/-- Stated weighted-sum bound `0.01246501`. -/
def weightedBound : ℚ := 1246501 / 100000000

/-- Stated Chernoff tail bound `0.00164`. -/
def tailBound : ℚ := 164 / 100000

/-- Stated total bound `0.01410362`. -/
def totalBound : ℚ := 1410362 / 100000000

/-- The two stated bounds sum to `0.01410501` exactly. -/
theorem bounds_sum :
    weightedBound + tailBound = 1410501 / 100000000 := by
  unfold weightedBound tailBound; norm_num

/-- Hence the corrected total consequence of the stated
bounds is `extra ≤ 0.01410501` (times `rho^S`, abstracted). -/
theorem total_le_corrected (weighted tail : ℚ)
    (hw : weighted ≤ weightedBound) (ht : tail ≤ tailBound) :
    weighted + tail ≤ 1410501 / 100000000 := by
  have h := bounds_sum
  linarith

/-- The stated total `0.01410362` does follow under the
sharper explicit hypothesis `weighted ≤ 0.01246362`. -/
theorem total_le_of_weighted_sharp (weighted tail : ℚ)
    (hw : weighted ≤ 623181 / 50000000) (ht : tail ≤ tailBound) :
    weighted + tail ≤ totalBound := by
  unfold tailBound totalBound at *
  linarith

/-- The stated total also follows under the sharper tail
hypothesis `tail ≤ 0.00163861`. -/
theorem total_le_of_tail_sharp (weighted tail : ℚ)
    (hw : weighted ≤ weightedBound)
    (ht : tail ≤ 163861 / 100000000) :
    weighted + tail ≤ totalBound := by
  unfold weightedBound totalBound at *
  linarith

/-- Counterexample to the uncorrected implication: at both
stated bounds exactly, the sum exceeds the stated total. -/
theorem bounds_exceed_total :
    totalBound < weightedBound + tailBound := by
  unfold weightedBound tailBound totalBound; norm_num

/-- Abstract finite packaging: if the terms `P j` vanish
for `j < 11` (first nonzero at `j = 11`, explicit
hypothesis) then the sum over `j ≤ 300` equals the sum
over `11 ≤ j ≤ 300`. -/
theorem sum_eq_from_eleven (P : ℕ → ℚ)
    (h0 : ∀ j, j < 11 → P j = 0) :
    ∑ j ∈ Finset.range 301, P j =
      ∑ j ∈ Finset.Icc 11 300, P j := by
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro j hj hjnot
    apply h0
    by_contra hge
    push_neg at hge
    apply hjnot
    simp only [Finset.mem_Icc]
    simp only [Finset.mem_range] at hj
    omega

/-- Abstract `rho^S` scaling: a total bound `extra ≤ c`
with `0 ≤ rho^S` gives `extra * rho^S ≤ c * rho^S`. -/
theorem scaled_total_le (extra c rhoS : ℚ)
    (h : extra ≤ c) (hr : 0 ≤ rhoS) :
    extra * rhoS ≤ c * rhoS :=
  mul_le_mul_of_nonneg_right h hr

end CollatzConjecture.ExtraSeries72afArithmetic
