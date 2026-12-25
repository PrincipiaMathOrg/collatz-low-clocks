import Mathlib.Tactic

-- 31-step lower distance, fourth staged slice
-- (lean-dc3552f33c67; LowerDistance31Core,
-- LowerDistanceSearchCore, LowerDistanceResidueCore landed).
-- Distinct exact coordinate factor/residue arithmetic and
-- interval-envelope checker soundness interfaces.
-- NOT established: 31-step lower distance for normalized
-- (15,-5791591), forward/reverse search, exact invariant,
-- interval-envelope checker validation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceEnvelopeCore

/-- Exact factorization of the normalized coordinate. -/
theorem coordinate_factor :
    5791591 = 13 * 445507 ∧ Nat.gcd 15 5791591 = 1 := by
  norm_num

theorem coordinate_fixed_residues :
    5791591 % 576 = 487 ∧ 5791591 % 729 = 415 ∧
    5791591 % 1024 = 871 := by
  norm_num

/-- Binary search-tree size through depth 30 (exact count
    only; this does not perform the stated search). -/
theorem binary_tree_size :
    (∑ i ∈ Finset.range 31, 2 ^ i) = 2147483647 := by
  norm_num [Finset.sum_range_succ]

/-- Envelope-checker soundness interface: if a checker
    rejects every length below 31 and rejection is sound
    (no path of a rejected length), then no path is shorter
    than 31. Both facts are explicit hypotheses. -/
theorem envelope_sound {path : ℕ → Prop} {rejects : ℕ → Prop}
    (hreject : ∀ s, s < 31 → rejects s)
    (hsound : ∀ s, rejects s → ¬ path s) :
    ∀ s, path s → 31 ≤ s := by
  intro s hs
  by_contra hlt
  exact hsound s (hreject s (by omega)) hs

/-- Forward/reverse envelope interface: sound rejection in
    either orientation excludes shorter paths in that
    orientation; conjunction form only. -/
theorem envelope_orientations
    {fwd rev : ℕ → Prop} {rejects : ℕ → Prop}
    (hreject : ∀ s, s < 31 → rejects s)
    (hf : ∀ s, rejects s → ¬ fwd s)
    (hr : ∀ s, rejects s → ¬ rev s) :
    (∀ s, fwd s → 31 ≤ s) ∧ ∀ s, rev s → 31 ≤ s :=
  ⟨envelope_sound hreject hf, envelope_sound hreject hr⟩

/-- Exact-distance interface from a 31-step wallet and a
    sound envelope exclusion of all shorter lengths. -/
theorem exact_of_envelope {path : ℕ → Prop} {rejects : ℕ → Prop}
    (h31 : path 31)
    (hreject : ∀ s, s < 31 → rejects s)
    (hsound : ∀ s, rejects s → ¬ path s) :
    path 31 ∧ ∀ s, path s → 31 ≤ s :=
  ⟨h31, envelope_sound hreject hsound⟩

end CollatzConjecture.LowerDistanceEnvelopeCore
