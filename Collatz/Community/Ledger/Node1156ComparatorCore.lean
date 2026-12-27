import Mathlib.Tactic

-- Node-1156 marked siblings, second staged slice
-- (lean-300f1835038f; first slice Node1156SiblingsCore
-- landed check 2c6e61d0e7f04120bc22ff10cd1757f6).
-- Exact phase/mask arithmetic from the part statement and
-- abstract transfer/comparator assembly forms.
-- NOT established: actual phase z=147 mod 1024 closure,
-- 20-bit accepts mask, common live source O, D/F marking,
-- final current-rank comparator assembly.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.Node1156ComparatorCore

theorem phase_arithmetic :
    147 + 1024 = 1171 ∧ 147 % 2 = 1 ∧ 1024 = 2 ^ 10 ∧
    2 ^ 20 = 1024 * 1024 := by
  norm_num

/-- Phase values at consecutive parameters differ by 1024. -/
theorem phase_step (t : ℕ) :
    (147 + 1024 * (t + 1)) - (147 + 1024 * t) = 1024 := by
  omega

/-- Transfer form: unshielded siblings transfer marking
    through a transfer relation, as in the named reuse. -/
theorem transfer_marking {Node : Type*}
    (unshielded marked : Node → Prop)
    (transfer : Node → Node → Prop)
    (h : ∀ a b, unshielded a → transfer a b → marked b)
    {a b : Node} (ha : unshielded a) (hab : transfer a b) :
    marked b := h a b ha hab

/-- Comparator assembly form: both sibling terminals marked
    and source live give the assembled conjunction. -/
theorem comparator_assembly {Node : Type*}
    (marked live : Node → Prop) {o d f : Node}
    (ho : live o) (hd : marked d) (hf : marked f) :
    live o ∧ marked d ∧ marked f := ⟨ho, hd, hf⟩

/-- Strict budget form: price below budget leaves a positive
    integer remainder. -/
theorem strict_budget_gap {price budget : ℕ}
    (h : price < budget) : 1 ≤ budget - price := by omega

end CollatzConjecture.Node1156ComparatorCore
