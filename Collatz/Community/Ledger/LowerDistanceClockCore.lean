import Mathlib.Tactic

-- 31-step lower distance, sixth staged slice
-- (lean-dc3552f33c67; LowerDistance31Core,
-- LowerDistanceSearchCore, LowerDistanceResidueCore,
-- LowerDistanceEnvelopeCore, LowerDistanceInvariantCore
-- landed).
-- Distinct exact clock/count arithmetic and checker
-- interfaces with hypotheses explicit.
-- NOT established: 31-step lower distance for normalized
-- (15,-5791591), forward/reverse search, exact invariant,
-- interval-envelope checker validation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceClockCore

/-- Exact residues of the normalized coordinate magnitude
    5791591 at moduli not used in earlier slices. -/
theorem coordinate_clock_residues :
    5791591 % 7 = 1 ∧ 5791591 % 11 = 3 ∧
    5791591 % 17 = 14 ∧ 5791591 % 19 = 11 ∧
    5791591 % 31 = 16 ∧ 5791591 % 576 = 487 ∧
    5791591 % 729 = 415 := by
  norm_num

theorem coordinate_division :
    5791591 = 15 * 386106 + 1 ∧ Nat.gcd 15 5791591 = 1 := by
  norm_num

/-- Meet-in-the-middle split of the 31-step window:
    31 = 15 + 16, with exact binary/ternary frontier sizes
    (counts only; no search is performed here). -/
theorem meet_split :
    31 = 15 + 16 ∧ 2 ^ 15 = 32768 ∧ 2 ^ 16 = 65536 ∧
    3 ^ 15 = 14348907 ∧ 3 ^ 16 = 43046721 := by
  norm_num

/-- Binary tree node count through depth 31 (exact count
    only). -/
theorem binary_tree_size :
    (∑ i ∈ Finset.range 32, 2 ^ i) = 4294967295 := by
  norm_num [Finset.sum_range_succ]

theorem clock_scale :
    15 * 2 ^ 31 = 32212254720 ∧ 2 ^ 31 = 2147483648 := by
  norm_num

/-- Checker-soundness interface: if a checker accepts and
    acceptance implies no hit below 31 (explicit), then no
    hit occurs below 31. The implication is the unproved
    validation input. -/
theorem checker_sound_form {accepts : Prop} {hit : ℕ → Prop}
    (hacc : accepts)
    (hsound : accepts → ∀ s, s < 31 → ¬ hit s) :
    ∀ s, s < 31 → ¬ hit s :=
  hsound hacc

/-- Exact clock from a 31-step wallet plus checker-backed
    necessity, both explicit. -/
theorem exact_clock_form {accepts : Prop} {hit : ℕ → Prop}
    (h31 : hit 31) (hacc : accepts)
    (hsound : accepts → ∀ s, s < 31 → ¬ hit s) :
    hit 31 ∧ ∀ s, hit s → 31 ≤ s := by
  refine ⟨h31, fun s hs => by
    by_contra hlt
    exact checker_sound_form hacc hsound s (by omega) hs⟩

end CollatzConjecture.LowerDistanceClockCore
