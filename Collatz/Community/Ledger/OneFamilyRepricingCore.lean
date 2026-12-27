import Collatz.Community.Ledger.VariableClockRay40Core

/- One-family certificate repricing, receiver trichotomy
   (lean-4419032d7338), staged core. Count/density arithmetic
   and trichotomy/totality interfaces. NOT established here:
   leaf repricing data, receiver letter transfer, label merge,
   rank dichotomy, or the Paid residual equivalence. Per the
   critic note, density does not turn rare into none; the
   pointwise link remains open. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.OneFamilyRepricingCore

/-- Leaf split: 6015 physical + 27 tariff = 6042 leaves, and
    the densities 1489739/1492992 + 3253/1492992 sum to 1. -/
theorem leaf_split :
    6015 + 27 = 6042 ∧ 1489739 + 3253 = 1492992 ∧
      (1489739 : ℚ) / 1492992 + 3253 / 1492992 = 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Covered density zero in the finite base: no covered leaves
    among the 6042. -/
theorem covered_zero : (0 : ℚ) / 6042 = 0 := by norm_num

/-- Receiver trichotomy interface: every receiver is physical,
    tariff, or covered; with covered empty, every receiver is
    physical or tariff. Trichotomy and emptiness are caller
    hypotheses. -/
theorem trichotomy_reduce {Receiver : Type}
    {physical tariff covered : Receiver → Prop}
    (htri : ∀ r, physical r ∨ tariff r ∨ covered r)
    (hempty : ∀ r, ¬ covered r) :
    ∀ r, physical r ∨ tariff r := by
  intro r
  rcases htri r with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (hempty r)

/-- Totality equivalence interface: total scheme iff Paid
    residual, as caller hypotheses in both directions. -/
theorem totality_iff_residual {total residual : Prop}
    (hfwd : total → residual) (hbwd : residual → total) :
    total ↔ residual :=
  ⟨hfwd, hbwd⟩

end CollatzConjecture.OneFamilyRepricingCore
