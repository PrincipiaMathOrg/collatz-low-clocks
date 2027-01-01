import Mathlib

/-!
b81_42 `v = 4775 mod 16384` chart: core.

Source part `lean-0be47f93bc21`: buyer
`B(v) = 3262650918149458 + 4874877920083968 v` restricted
to `v = 4775 + 16384 u`, 1913-helper pool plus
`H = Form(3456092364725789731491634, 2^71 * 3^7)`, prove
`NativeProfileFlow.Supported` on every `u` via 24 leaves
(`n-56d9ae7d90`); with sibling `v = 12967 mod 16384` this
gives the whole chart `v = 4775 mod 8192`.

This file proves exact chart arithmetic and assembly
mechanism, with leaves/pool as explicit hypotheses:
* `4775 + 8192 = 12967`, both `≡ 4775 (mod 8192)`;
* `v = 4775 + 16384 u` implies `v % 8192 = 4775` and
  `v % 16384 = 4775`;
* whole-chart assembly: Supported on both halves gives
  Supported on `v % 8192 = 4775`, under the stated
  dichotomy hypothesis.

NOT established here: the 24 leaves, signed helper paths,
1913-helper pool, `H` receipt, or `Supported` itself.
Those are explicit hypotheses / open links.  Remaining
Source cases are unproved; `noDivergentOrbit` and
`noNontrivialCycle` are not discharged.
-/

namespace CollatzConjecture.B81ChartCore

/-- Exact chart split anchors. -/
theorem chart_anchors :
    4775 + 8192 = 12967 ∧ 4775 % 8192 = 4775 ∧
    12967 % 8192 = 4775 ∧ 16384 = 2 * 8192 := by
  norm_num

/-- Restricted buyer parameter residues. -/
theorem v_residues (u : ℕ) :
    (4775 + 16384 * u) % 8192 = 4775 ∧
    (4775 + 16384 * u) % 16384 = 4775 := by
  omega

/-- Whole-chart assembly from the two halves, under the
stated dichotomy hypothesis. -/
theorem whole_chart {supported : ℕ → Prop}
    (hleft : ∀ u, supported (4775 + 16384 * u))
    (hright : ∀ u, supported (12967 + 16384 * u))
    {v : ℕ} (hv : v % 8192 = 4775)
    (hdich : (∃ u, v = 4775 + 16384 * u) ∨
      ∃ u, v = 12967 + 16384 * u) :
    supported v := by
  rcases hdich with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact hleft u
  · exact hright u

end CollatzConjecture.B81ChartCore
