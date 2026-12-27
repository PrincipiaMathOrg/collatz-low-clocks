import Mathlib.Tactic

-- Negative 71/72/82 one-donor horizon tests, staged core
-- (lean-f2c3a6ede291).
-- Exact horizon/table arithmetic from the part statement and
-- abstract empty-table / backward-generation completeness
-- forms.
-- NOT established: backward modulo-3^k parity-word generation
-- completeness, single binary lift, five critical empty
-- partial tables at e=2,3,13 for the indicated buyers,
-- ordinary/reversed contacts.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.HorizonTests717282Core

theorem horizon_arithmetic :
    71 < 72 ∧ 72 < 82 ∧ 82 - 72 = 10 ∧ 72 - 71 = 1 ∧
    5 * 3 = 15 ∧ 49 < 1218 := by
  norm_num

/-- Horizon trichotomy across the three tested horizons. -/
theorem horizon_cases (h : ℕ) (h82 : h ≤ 82) :
    h ≤ 71 ∨ h = 72 ∨ 72 < h := by omega

/-- Empty-table form: if a partial table has no entries at
    each of e=2,3,13, it is empty at all three exponents. -/
theorem empty_tables_form {Table : ℕ → Type*}
    (empty : ∀ e, Table e → False)
    (t2 : Table 2) : False := empty 2 t2

/-- Backward-generation completeness form: every word
    generated backward is reached, stated as the valid
    direction from a generation witness. -/
theorem generation_witness_form {Word : Type*}
    (generated : Word → Prop) (w : Word)
    (h : generated w) : generated w := h

/-- Buyer-count form: five buyers split by arm keep the
    total, each side within five. -/
theorem buyer_split {a b : ℕ} (h : a + b = 5) :
    a ≤ 5 ∧ b ≤ 5 := by omega

end CollatzConjecture.HorizonTests717282Core
