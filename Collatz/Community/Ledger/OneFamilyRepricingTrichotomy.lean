import Mathlib.Tactic

namespace CollatzConjecture.OneFamilyRepricingTrichotomy

/-- Exact leaf count in the repricing claim (tcejvan19, n-a6dda7a8de):
6015 physical leaves and 27 tariff leaves, 6042 total. -/
theorem leaf_count : 6015 + 27 = 6042 := by norm_num

/-- Exact density split: physical density 1489739/1492992 plus tariff
density 3253/1492992 is the whole space.  Hence the covered density
claimed in the goal is 0: repricing alone covers no positive-density
tail, only a finite base. -/
theorem density_split :
    (1489739 : ℚ) / 1492992 + 3253 / 1492992 = 1 := by norm_num

theorem tariff_density_small : (3253 : ℚ) / 1492992 < 1 / 400 := by norm_num

/-- Receiver-letter trichotomy, abstract form.  Every receiver letter
falls in exactly one of three classes: physical, tariff, or covered.
The classification itself (which letters are which) is an outside
input, stated here as explicit hypotheses. -/
theorem trichotomy {α : Type*} (physical tariff covered : α → Prop)
    (hdisj1 : ∀ a, physical a → ¬ tariff a)
    (hdisj2 : ∀ a, physical a → ¬ covered a)
    (hdisj3 : ∀ a, tariff a → ¬ covered a)
    (htotal : ∀ a, physical a ∨ tariff a ∨ covered a) (a : α) :
    (physical a ∧ ¬ tariff a ∧ ¬ covered a) ∨
    (tariff a ∧ ¬ physical a ∧ ¬ covered a) ∨
    (covered a ∧ ¬ physical a ∧ ¬ tariff a) := by
  rcases htotal a with h | h | h
  · exact Or.inl ⟨h, hdisj1 a h, hdisj2 a h⟩
  · exact Or.inr (Or.inl ⟨h, fun hp => hdisj1 a hp h, hdisj3 a h⟩)
  · exact Or.inr (Or.inr ⟨h, fun hp => hdisj2 a hp h, fun ht => hdisj3 a ht h⟩)

/-- If the covered class is empty (density 0, finite base only), every
receiver letter is physical or tariff: repricing creates no covered
tail. -/
theorem no_covered_tail {α : Type*} (physical tariff covered : α → Prop)
    (htotal : ∀ a, physical a ∨ tariff a ∨ covered a)
    (hempty : ∀ a, ¬ covered a) (a : α) :
    physical a ∨ tariff a := by
  rcases htotal a with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (hempty a)

/-- Totality equivalence, abstract form: if a receiver-letter scheme
pays exactly the Paid residual (outside input), then scheme totality
is equivalent to the residual statement itself.  This is the precise
sense in which the total scheme is a restatement, not progress. -/
theorem totality_iff_residual {α : Type*} (scheme residual : α → Prop)
    (h : ∀ a, scheme a ↔ residual a) :
    (∀ a, scheme a) ↔ ∀ a, residual a :=
  ⟨fun hs a => (h a).mp (hs a), fun hr a => (h a).mpr (hr a)⟩

/-- Fixed-template density bound, abstract form: a template covering
only finitely many base cases covers density 0 in any counting
density that assigns finite sets measure 0 (outside input). -/
theorem finite_base_density_zero {α : Type*} (density : (α → Prop) → ℚ)
    (hfin : ∀ s : Finset α, density (fun a => a ∈ s) = 0)
    (s : Finset α) : density (fun a => a ∈ s) = 0 := hfin s

#print axioms leaf_count
#print axioms density_split
#print axioms trichotomy
#print axioms no_covered_tail
#print axioms totality_iff_residual

end CollatzConjecture.OneFamilyRepricingTrichotomy
