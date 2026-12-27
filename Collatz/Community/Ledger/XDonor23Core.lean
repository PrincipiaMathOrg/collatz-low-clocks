import Mathlib

/-!
# No comparable X-donor m ≤ 23 meets C(1,11): abstract core

Part `lean-73dab243f4f5`.  Suffix-pattern reduction
interface: a comparable on-profile X-attached donor
of depth `m ≤ 23` would carry a pattern index `u`
with `14 ≤ u` (smallest pattern) and `u ≤ 13`
(from `alpha < 1` at depth `≤ 23`), which is
impossible — pointwise, for every such donor.
Plus the exact union fraction arithmetic
`68714 / 10460353203 = 68714 / 3^21` as a disjoint
address-ball coverage sum interface; no
density-to-pointwise claim is made.

Explicit remaining, not proved here: the
`Psi(ell) = 1040 * (3/2)^V mod 3^(V+16)` reduction,
the 59-pattern list, donor/profile identification,
and the `Q(B)` on `S` one-family-rank link toward
`noNontrivialCycle` and `noDivergentOrbit`.
Collatz is not proved.
-/

namespace XDonor23Core

/-- Pattern contradiction: `14 ≤ u` and `u ≤ 13`
cannot both hold. -/
theorem pattern_contradiction {u : ℕ}
    (hsmall : 14 ≤ u) (halpha : u ≤ 13) : False := by
  omega

/-- No compatible donor at depth `≤ 23`: every
candidate donor carries a pattern index satisfying
both bounds, hence none exists.  Pointwise over
every candidate. -/
theorem no_donor_le_23 {D : Type*}
    {depth pattern : D → ℕ} {Compatible : D → Prop}
    (hsmall : ∀ d : D, Compatible d → depth d ≤ 23 →
      14 ≤ pattern d)
    (halpha : ∀ d : D, Compatible d → depth d ≤ 23 →
      pattern d ≤ 13) :
    ¬ ∃ d : D, Compatible d ∧ depth d ≤ 23 := by
  rintro ⟨d, hcomp, hdepth⟩
  exact pattern_contradiction
    (hsmall d hcomp hdepth) (halpha d hcomp hdepth)

/-- Exact union fraction: denominator is `3^21`. -/
theorem union_fraction :
    (68714 : ℚ) / 10460353203 = 68714 / 3 ^ 21 := by
  norm_num

/-- The union fraction is below `1 / 100000`. -/
theorem union_fraction_lt :
    (68714 : ℚ) / 10460353203 < 1 / 100000 := by
  norm_num

/-- Disjoint coverage sum interface: pairwise
disjoint address balls with coverages summing to
the union numerator give the union fraction.
The disjointness/coverage data are explicit
hypotheses; no pointwise conclusion is drawn
from the density. -/
theorem union_of_disjoint {ι : Type*} [Fintype ι]
    {coverage : ι → ℕ}
    (hsum : ∑ i, coverage i = 68714) :
    (∑ i, (coverage i : ℚ)) / 10460353203 =
      68714 / 10460353203 := by
  rw [← Nat.cast_sum, hsum]
  norm_num

/-- Depth window arithmetic: `13 ≤ m ≤ 23` is the
reduction range, `m ≤ 32` the union range. -/
theorem depth_windows {m : ℕ} (hm : m ≤ 23) :
    m ≤ 32 ∧ 44 ≤ 44 + m := by
  omega

end XDonor23Core
