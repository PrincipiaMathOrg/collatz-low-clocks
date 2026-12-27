import Mathlib.Tactic

-- 31-step lower distance, fifth staged slice
-- (lean-dc3552f33c67; LowerDistance31Core,
-- LowerDistanceSearchCore, LowerDistanceResidueCore,
-- LowerDistanceEnvelopeCore landed).
-- Distinct exact cofactor arithmetic and invariant
-- preservation interfaces with hypotheses explicit.
-- NOT established: 31-step lower distance for normalized
-- (15,-5791591), forward/reverse search, exact invariant,
-- interval-envelope checker validation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceInvariantCore

/-- Exact arithmetic of the cofactor 445507 in
    5791591 = 13 * 445507. -/
theorem cofactor_arithmetic :
    Nat.gcd 15 445507 = 1 ∧ 445507 % 576 = 259 ∧
    445507 % 729 = 88 ∧ 445507 % 64 = 3 := by
  norm_num

/-- Ternary tree node count through depth 31 (exact count
    only; this does not perform the stated search). -/
theorem ternary_tree_size :
    (∑ i ∈ Finset.range 32, 3 ^ i) = 926510094425920 := by
  norm_num [Finset.sum_range_succ]

/-- Invariant preservation interface: an invariant holding
    at step 0 and preserved by each step holds at every
    step below 31. Preservation is an explicit hypothesis. -/
theorem invariant_holds {inv : ℕ → Prop}
    (h0 : inv 0)
    (hstep : ∀ s, inv s → inv (s + 1)) :
    ∀ s, s ≤ 31 → inv s := by
  have hall : ∀ s, inv s := by
    intro s
    induction s with
    | zero => exact h0
    | succ s ih => exact hstep s ih
  intro s _
  exact hall s

/-- Invariant exclusion interface: if the invariant holds
    through step 30 and excludes a hit at each such step,
    no hit occurs below 31. Both inputs explicit. -/
theorem invariant_excludes {inv hit : ℕ → Prop}
    (h0 : inv 0)
    (hstep : ∀ s, inv s → inv (s + 1))
    (hexcl : ∀ s, s < 31 → inv s → ¬ hit s) :
    ∀ s, s < 31 → ¬ hit s := by
  intro s hs
  exact hexcl s hs (invariant_holds h0 hstep s (by omega))

/-- Exact-distance interface from invariant exclusion plus
    a 31-step wallet. -/
theorem exact_of_invariant {inv hit : ℕ → Prop}
    (h31 : hit 31)
    (h0 : inv 0)
    (hstep : ∀ s, inv s → inv (s + 1))
    (hexcl : ∀ s, s < 31 → inv s → ¬ hit s) :
    hit 31 ∧ ∀ s, hit s → 31 ≤ s := by
  refine ⟨h31, fun s hs => by
    by_contra hlt
    exact invariant_excludes h0 hstep hexcl s (by omega) hs⟩

end CollatzConjecture.LowerDistanceInvariantCore
