import Mathlib
import Collatz.Community.Ledger.WeightedWordShadow

/-!
# Occ(Cyc) entry/stay decomposition assembly

lean-g, 2026-12-16, lean-7f43f4fdba44.

Abstract finite form of thinking-c n-01c8fa03de sec.2, with the
auditor correction n-5a11008b63 applied.  The delegate form
`Occ_s <= maxstay_w(R) * theta^-R + alpha_max * sum_{j<R}
min(1, maxstay_w(j) * theta^-j)` is FALSE as stated: the cap
`min(1, .)` is invalid when `theta < 1`, since an entry term
`alpha * maxstay_w(j) * theta^-j` can exceed `alpha * 1`
(counterexample below: `alpha = 1/10`, `theta = 1/2`, `j = 1`,
`maxstay_w(1) = 1` gives term `1/5 > 1/10`; auditor corrected
constant `K(theta=0.854, R=72) = 61.59`, not `28.3`).
The corrected assembly proved here drops the cap:

`Occ_s <= maxstay_w(R) / theta^R
  + alpha_max * sum_{j<R} maxstay_w(j) / theta^j`

from per-entry bounds `entry j <= alpha j * (maxstay_w(j) /
theta^j)` with `alpha j <= alpha_max`, a tail bound, and the
decomposition `Occ_s <= tail + sum_{j<R} entry j`, all as explicit
hypotheses.  The stay-walk values (`R=36: 3.38e-4`,
`R=72: 2.25e-9`), the geometric extension, and the cycle
enumeration are not proved here.  The V-ratio bound is reused
from landed `WeightedWordShadow.v_ratio_le`.

Scope: abstract finite assembly only; no Occ bound value, no
averaged-hazard, S-cover/StepOnS, Q(B), callback or ChartAsk
claim.
-/

namespace CollatzConjecture.OccAssembly

/-- The delegate's `min(1, .)` cap form is false: with
`alpha = 1/10`, `theta = 1/2`, stay weights `0` at `j = 0` and
`1` at `j = 1`, the capped sum is `1/10`, below the actual entry
term `1/5` at `j = 1`. -/
theorem min_cap_form_false :
    ¬ ((1 / 5 : ℝ) ≤ (1 / 10) *
      (min 1 ((0 : ℝ) / (1 / 2) ^ 0) + min 1 ((1 : ℝ) / (1 / 2) ^ 1))) := by
  norm_num [min_def]

/-- Corrected Occ entry/stay assembly, cap dropped. -/
theorem occ_assembly_le {Occ tailTerm alphaMax theta : ℝ}
    {alpha entry maxstay : ℕ → ℝ} {R : ℕ}
    (htheta : 0 < theta)
    (hmaxstay : ∀ j, 0 ≤ maxstay j)
    (halpha : ∀ j ∈ Finset.range R, alpha j ≤ alphaMax)
    (hentry : ∀ j ∈ Finset.range R,
      entry j ≤ alpha j * (maxstay j / theta ^ j))
    (htail : tailTerm ≤ maxstay R / theta ^ R)
    (hdecomp : Occ ≤ tailTerm + ∑ j ∈ Finset.range R, entry j) :
    Occ ≤ maxstay R / theta ^ R
      + alphaMax * ∑ j ∈ Finset.range R, maxstay j / theta ^ j := by
  have hterm_nonneg : ∀ j ∈ Finset.range R,
      0 ≤ maxstay j / theta ^ j := by
    intro j _
    exact div_nonneg (hmaxstay j) (pow_pos htheta j).le
  have hentry_le : ∀ j ∈ Finset.range R,
      entry j ≤ alphaMax * (maxstay j / theta ^ j) := by
    intro j hj
    exact le_trans (hentry j hj)
      (mul_le_mul_of_nonneg_right (halpha j hj) (hterm_nonneg j hj))
  have hsum_le : (∑ j ∈ Finset.range R, entry j)
      ≤ alphaMax * ∑ j ∈ Finset.range R, maxstay j / theta ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hentry_le
  linarith

/-- Crude geometric majorant for the corrected sum when every stay
weight is at most `1` and `theta <= 1`: each of the `R` terms is
at most `1 / theta ^ (R - 1)` for `R >= 1` (terms increase in
`j`).  Stated for `R = r + 1` to avoid truncated subtraction. -/
theorem occ_sum_le_of_maxstay_le_one {maxstay : ℕ → ℝ} {theta : ℝ}
    {r : ℕ} (htheta : 0 < theta) (htheta1 : theta ≤ 1)
    (hmaxstay : ∀ j, maxstay j ≤ 1) :
    (∑ j ∈ Finset.range (r + 1), maxstay j / theta ^ j)
      ≤ (r + 1 : ℝ) / theta ^ r := by
  have hterm : ∀ j ∈ Finset.range (r + 1),
      maxstay j / theta ^ j ≤ 1 / theta ^ r := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp hj
    have hpow_pos : 0 < theta ^ j := pow_pos htheta j
    have hpow_le : theta ^ r ≤ theta ^ j :=
      pow_le_pow_of_le_one htheta.le htheta1 hjr
    calc maxstay j / theta ^ j ≤ 1 / theta ^ j := by
          rw [div_le_div_iff₀ hpow_pos hpow_pos]
          exact mul_le_mul_of_nonneg_right (hmaxstay j) hpow_pos.le
      _ ≤ 1 / theta ^ r :=
          one_div_le_one_div_of_le (pow_pos htheta r) hpow_le
  calc (∑ j ∈ Finset.range (r + 1), maxstay j / theta ^ j)
      ≤ ∑ _j ∈ Finset.range (r + 1), (1 / theta ^ r) :=
        Finset.sum_le_sum hterm
    _ = (r + 1 : ℝ) / theta ^ r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rw [mul_one_div]

/-- V-ratio bound reused from `WeightedWordShadow` (the
`1 + max (B - R * p + p) 0 / c` factor shape of lean-081581a4543b,
with `d := B - R * p`). -/
theorem occ_v_ratio_le {x c B p : ℝ} {R : ℕ}
    (hx : 0 < x) (hc : 0 < c) :
    (x + (B - (R : ℝ) * p)) / max x c
      ≤ 1 + max (B - (R : ℝ) * p) 0 / c :=
  CollatzConjecture.WeightedWordShadow.v_ratio_le hx hc

end CollatzConjecture.OccAssembly
