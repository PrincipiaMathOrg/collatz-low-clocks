import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.NestedEventMomentCore

/- Abstract nested-event moment core for
lean-aec7422efb41 (nested-event block moments for an
O(sqrt r) two-arm original extension). Proved:
(1) dyadic block variances sum: blocks of lengths
    summing to `r` have total conditional variance
    `r/4`; (2) second-moment bound `≤ r` gives
    first-moment bound `≤ sqrt r` under the explicit
    Jensen hypothesis `(E|X|)^2 ≤ E[X^2]`;
(3) nested probability ratio bounds from
    `c/sqrt k ≤ Pr ≤ C/sqrt k`; (4) purchase window
    width arithmetic `K+225+r` to `K+225+r+w`.
NOT proved here: native failure events, affine arm
identification, WalletArmWordMoments, solver, genuine
purchase counting. Collatz is not proved. -/

theorem block_variance_sum {ι : Type*} (s : Finset ι)
    {len : ι → ℝ} {r : ℝ}
    (hsum : ∑ i ∈ s, len i = r) :
    ∑ i ∈ s, len i / 4 = r / 4 := by
  rw [← Finset.sum_div, hsum]

theorem first_moment_sqrt {m second r : ℝ}
    (_hm : 0 ≤ m) (hJensen : m ^ 2 ≤ second)
    (hsecond : second ≤ r) :
    m ≤ Real.sqrt r := by
  exact Real.le_sqrt_of_sq_le (le_trans hJensen hsecond)

theorem nested_ratio {c C pk pr : ℝ} {k r : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hr : 0 < r)
    (hpk_lo : c / Real.sqrt k ≤ pk)
    (hpr_hi : pr ≤ C / Real.sqrt r)
    (hC : 0 ≤ C) :
    pr / pk ≤ (C / c) * (Real.sqrt k / Real.sqrt r) := by
  have hpk_pos : 0 < pk :=
    lt_of_lt_of_le (by positivity) hpk_lo
  rw [div_le_iff₀ hpk_pos]
  calc pr ≤ C / Real.sqrt r := hpr_hi
    _ = (C / c) * (Real.sqrt k / Real.sqrt r) * (c / Real.sqrt k) := by
        field_simp
    _ ≤ (C / c) * (Real.sqrt k / Real.sqrt r) * pk := by
        gcongr

theorem window_width (K r w : ℕ) :
    (K + 225 + r + w) - (K + 225 + r) = w := by omega

end CollatzConjecture.NestedEventMomentCore
