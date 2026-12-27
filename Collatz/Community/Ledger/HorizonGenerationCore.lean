import Mathlib.Tactic

-- Negative 71/72/82 one-donor horizon tests, second staged
-- slice (lean-f2c3a6ede291; first slice
-- HorizonTests717282Core landed check
-- bd96567bebc64dc0b0a2cb19c64144b1).
-- Exact horizon arithmetic from the part statement and
-- abstract generation/lift/empty-table transfer forms.
-- NOT established: backward modulo-3^k parity-word
-- generation completeness, single binary lift, five empty
-- partial tables at e=2,3,13, both contact orientations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.HorizonGenerationCore

theorem horizon_arithmetic :
    71 < 72 ∧ 72 < 82 ∧ 82 - 71 = 11 ∧ 1218 = 2 * 609 ∧
    49 = 7 * 7 := by
  norm_num

/-- Generation completeness form: every word generated gives
    generation at each named word. -/
theorem generation_form {Word : Type*}
    (generated : Word → Prop) (h : ∀ w, generated w)
    (w : Word) : generated w := h w

/-- Binary lift form: a unique lift gives existence and
    uniqueness conjunction, as a form only. -/
theorem binary_lift_form {Lift : Type*}
    (isLift : Lift → Prop) (h : ∃! l, isLift l) :
    ∃ l, isLift l := by
  obtain ⟨l, hl, _⟩ := h
  exact ⟨l, hl⟩

/-- Empty-table form at the three critical exponents. -/
theorem empty_tables_form {empty : ℕ → Prop}
    (h2 : empty 2) (h3 : empty 3) (h13 : empty 13) :
    empty 2 ∧ empty 3 ∧ empty 13 := ⟨h2, h3, h13⟩

/-- Both-orientation form: ordinary and reversed contacts
    both empty give the conjunction. -/
theorem both_orientations_form {ordinary reversed : Prop}
    (h1 : ordinary) (h2 : reversed) :
    ordinary ∧ reversed := ⟨h1, h2⟩

end CollatzConjecture.HorizonGenerationCore
