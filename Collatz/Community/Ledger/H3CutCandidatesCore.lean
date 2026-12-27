/- Second H3 cut candidates: residue-class core.
   Part lean-2cd1fa517ce3.  Header/exit/helper identification is
   explicit hypotheses; this file proves the stated residue
   arithmetic: t=32 mod54 expands to {32,86} mod108, disjoint
   from t=50 mod108, with helper counts 8 and 3. -/

namespace H3CutCandidatesCore

theorem expand32 (t : Nat) :
    t % 54 = 32 ↔ t % 108 = 32 ∨ t % 108 = 86 := by
  omega

theorem disjoint_classes (t : Nat) :
    ¬ (t % 54 = 32 ∧ t % 108 = 50) := by
  omega

theorem helper_total : 8 + 3 = 11 := by decide

theorem headers : 134 ≤ 140 ∧ 140 - 134 = 6 := by decide

/-- Assembly with header/helper identification explicit. -/
theorem package
    (cut : Nat → Prop)
    (h1 : ∀ t, t % 54 = 32 → cut t)
    (h2 : ∀ t, t % 108 = 50 → cut t)
    (t : Nat) (ht : t % 54 = 32) :
    cut t ∧ (t % 108 = 32 ∨ t % 108 = 86) ∧ t % 108 ≠ 50 := by
  refine ⟨h1 t ht, (expand32 t).mp ht, ?_⟩
  intro h50
  exact disjoint_classes t ⟨ht, h50⟩

end H3CutCandidatesCore
