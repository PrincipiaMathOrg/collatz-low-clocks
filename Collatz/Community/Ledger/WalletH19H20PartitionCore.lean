import Mathlib.Tactic

-- Original-wallet H19/H20, third staged slice
-- (lean-933b0679ad65; WalletH19H20Core and
-- WalletH19H20BarrierCore already landed).
-- Distinct exact component-count / partition arithmetic.
-- NOT established: certificates, enumeration, incidence,
-- iff exports. Collatz not proved;
-- noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20PartitionCore

open Finset

theorem live314_factor :
    314 = 2 * 157 ∧ 314 % 2 = 0 ∧ 314 % 3 = 2 := by
  norm_num

theorem count_ratios :
    3 * 5056 = 15168 ∧ 15414 - 15168 = 246 ∧
    5056 + 10358 = 15414 ∧ 10 + 5046 = 5056 := by
  norm_num

/-- Partition interface: disjoint direct/comparator component
    sets covering a component set have additive counts. -/
theorem partition_card {α : Type*} [DecidableEq α]
    (direct comparator components : Finset α)
    (hdisj : Disjoint direct comparator)
    (hcover : direct ∪ comparator = components) :
    direct.card + comparator.card = components.card := by
  rw [← hcover, card_union_of_disjoint hdisj]

/-- Classification interface: every component direct or
    comparator, with the two classes exclusive, gives the
    exclusive dichotomy per component. -/
theorem classification_cases {α : Type*}
    (direct comparator : α → Prop)
    (hcover : ∀ c, direct c ∨ comparator c)
    (hexcl : ∀ c, ¬ (direct c ∧ comparator c)) (c : α) :
    (direct c ∧ ¬ comparator c) ∨
    (comparator c ∧ ¬ direct c) := by
  rcases hcover c with hd | hc
  · exact Or.inl ⟨hd, fun hc => hexcl c ⟨hd, hc⟩⟩
  · exact Or.inr ⟨hc, fun hd => hexcl c ⟨hd, hc⟩⟩

theorem height_step_values :
    3 ^ 20 = 3 * 3 ^ 19 ∧ 20 - 19 = 1 ∧
    9 * 3 ^ 19 = 10460353203 := by
  norm_num

end CollatzConjecture.WalletH19H20PartitionCore
