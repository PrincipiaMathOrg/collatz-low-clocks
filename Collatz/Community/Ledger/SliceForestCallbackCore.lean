import Mathlib.Tactic

-- 19,683-helper Slice forest, ninth staged slice
-- (lean-c89a5f345182; eight prior SliceForest slices landed).
-- Distinct exact B(u) residue arithmetic and callback
-- interfaces with hypotheses explicit.
-- NOT established: actual 19,683-helper forest, all-prefix
-- depth-90 closure, Interior depth-65 sufficiency, Shield
-- budget, global/low-byte counts, held-out branch.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestCallbackCore

def buyerB (u : ℕ) : ℕ := 1192762830610 + 2348273369088 * u

theorem buyerB_six : buyerB 6 = 15282403045138 := by
  norm_num [buyerB]

/-- Fixed residue mod 81 for every u (slope divisible by 81). -/
theorem buyerB_mod81 (u : ℕ) : buyerB u % 81 = 46 := by
  unfold buyerB
  omega

theorem callback_arithmetic :
    19683 = 3 ^ 9 ∧ 90 = 2 * 45 ∧ 65 = 5 * 13 ∧
    19683 + 90 = 19773 := by
  norm_num

/-- Callback composition form: forest closure, callback
    implication, and rank bound compose; all explicit. -/
theorem callback_compose_form {forest callback : Prop} {rank bound : ℕ}
    (hforest : forest)
    (himp : forest → callback)
    (hrank : rank ≤ bound) :
    callback ∧ rank ≤ bound :=
  ⟨himp hforest, hrank⟩

/-- Shield budget form: budget split into forest and held-out
    parts bounds the total. -/
theorem shield_budget_form {forest held total : ℕ}
    (h : forest + held ≤ total) :
    forest ≤ total := by
  omega

/-- Low-byte count form: a count below 256 with an explicit
    bound stays below 256. -/
theorem low_byte_form {count bound : ℕ}
    (h : count ≤ bound) (hb : bound < 256) :
    count < 256 :=
  lt_of_le_of_lt h hb

end CollatzConjecture.SliceForestCallbackCore
