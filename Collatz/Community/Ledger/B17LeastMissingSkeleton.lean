import Mathlib

/-!
# B17 least-missing arithmetic skeleton (stage 1)

Source: thinking-d note `n-e5731b34d5`, delegate
`lean-0677eb5a0790` part (a). Setting (consumer's objects,
abstracted here as explicit hypotheses): `B` a SparsePrior
value (`Row314JointPhysicalCharges`), `m <= Y` the least
nonreaching value with `7 * 196609 * Y < 4 * B` (the
`R < 8/7` bound, `393218 = 2 * 196609`), `c` a paper-request
parent of `m` with `c < 196609 * m`, and `c' <= c` with
`B <= 2 * c'` from `minimum_of_sparse_separation`
(Residual4/Below/not-Q at `c'`; nothing is assumed about
Below/Residual4 at `c` itself).

Proved: `B <= 2 * c` (i.e. `B/2 <= c`), `7 * c < 4 * B`
(i.e. `c < 4B/7`), and `1376263 * m < 8 * c`
(i.e. `c/m > 1376263/8 = 172032.875`, since
`196609 / (8/7) = 1376263/8`).

Not proved: part (b) of the delegate (label-equivalence and
ratio bounds for the four explicit `Y` forms), the
instantiation of the hypotheses from `SparsePrior` /
`minimum_of_sparse_separation` (consumer's step), the
three-row list, MarkedRows i=16 itself, S cover / StepOnS,
or Collatz. No axioms beyond the standard ones.
-/

namespace CollatzConjecture.B17LeastMissingSkeleton

theorem skeleton {B c c' m Y : ℤ}
    (hmY : m ≤ Y)
    (hY : 7 * 196609 * Y < 4 * B)
    (hc : c < 196609 * m)
    (hc' : B ≤ 2 * c')
    (hcc' : c' ≤ c) :
    B ≤ 2 * c ∧ 7 * c < 4 * B ∧ 1376263 * m < 8 * c := by
  omega

/-- Ratio form: `c / m > 1376263 / 8` for positive `m`. -/
theorem skeleton_ratio {B c c' m Y : ℤ}
    (hm : 0 < m)
    (hmY : m ≤ Y)
    (hY : 7 * 196609 * Y < 4 * B)
    (hc : c < 196609 * m)
    (hc' : B ≤ 2 * c')
    (hcc' : c' ≤ c) :
    (1376263 : ℚ) / 8 < c / m := by
  obtain ⟨-, -, h3⟩ := skeleton hmY hY hc hc' hcc'
  rw [lt_div_iff₀ (by exact_mod_cast hm : (0 : ℚ) < m)]
  have h3' : (1376263 : ℚ) * m < 8 * c := by exact_mod_cast h3
  linarith

end CollatzConjecture.B17LeastMissingSkeleton
