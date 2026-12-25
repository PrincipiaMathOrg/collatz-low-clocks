import Collatz.Community.Ledger.ReverseSuffixExclusionCore

-- Dense ternary licence blocks (abstract core).
-- Finite unions of exceptional sets, trit block refinement,
-- common owner clock for two donors, density bound interface.
-- PairedWalk.Sparse.finite, WalletDenseTritPaid.every and donor
-- identification are explicit caller hypotheses, NOT claimed.
-- Both open steps remain open. Collatz not proved.

namespace CollatzConjecture.DenseTritLicenceCore

/-- Finite union of two lower exceptional sets is finite. -/
theorem exceptional_union_finite {α : Type*} {s t : Set α}
    (hs : s.Finite) (ht : t.Finite) : (s ∪ t).Finite :=
  hs.union ht

/-- Block refinement: each trit block splits into three blocks
one trit longer, so licence blocks refine at every length. -/
theorem block_refinement (k a : ℕ) (ha : a < 3 ^ k) :
    a < 3 ^ (k + 1) ∧ a + 3 ^ k < 3 ^ (k + 1) ∧
    a + 2 * 3 ^ k < 3 ^ (k + 1) :=
  CollatzConjecture.TritPrefixPaidCore.prefix_extends k a ha

/-- Eventual common owner clock for two donors: past the max of
the two thresholds both properties hold. -/
theorem common_clock_two {P Q : ℕ → Prop} {T1 T2 : ℕ}
    (hP : ∀ t ≥ T1, P t) (hQ : ∀ t ≥ T2, Q t) :
    ∀ t ≥ max T1 T2, P t ∧ Q t :=
  fun t ht => ⟨hP t (le_trans (le_max_left T1 T2) ht),
    hQ t (le_trans (le_max_right T1 T2) ht)⟩

/-- Density interface: natural and lower Banach densities lie
between 0 and the upper Banach density, here equal to one. -/
theorem density_bounds {muNat muLower muUpper : ℚ}
    (h0 : 0 ≤ muNat) (h1 : muNat ≤ muUpper)
    (h2 : 0 ≤ muLower) (h3 : muLower ≤ muUpper)
    (hU : muUpper = 1) :
    0 ≤ muNat ∧ muNat ≤ 1 ∧ 0 ≤ muLower ∧ muLower ≤ 1 := by
  refine ⟨h0, ?_, h2, ?_⟩ <;> rw [hU] at h1 h3 <;> assumption

/-- A full trit block has density ratio one at every length. -/
theorem full_block_ratio (k : ℕ) :
    (3 : ℚ) ^ k / 3 ^ k = 1 := by
  apply div_self
  positivity

/-- Licence blocks are arbitrarily long: block counts 3^k grow
past any bound. -/
theorem blocks_unbounded (N : ℕ) : ∃ k, N < 3 ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt N (show 1 < 3 by norm_num)
  exact ⟨k, hk⟩

end CollatzConjecture.DenseTritLicenceCore
