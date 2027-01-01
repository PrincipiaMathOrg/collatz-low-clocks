import Mathlib.Tactic

-- 729-trit negative screen, eighth staged slice
-- (lean-49a064f77e0f; seven prior TritScreen slices landed).
-- Distinct exact V arithmetic and contact interfaces with
-- hypotheses explicit.
-- NOT established: signed certificate over 729 lifts to
-- depth 23, contact at 24, tariff/cofinal registrations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreenContactCore

theorem V_contact_residues :
    114241740 % 67 = 40 ∧ 114241740 % 71 = 42 ∧
    114241740 % 73 = 25 ∧ 114241740 % 79 = 77 ∧
    114241740 % 83 = 42 ∧ 114241740 % 89 = 5 ∧
    114241740 % 97 = 87 ∧ 114241740 % 8192 = 4300 := by
  norm_num

theorem contact_arithmetic :
    729 = 3 ^ 6 ∧ 23 + 1 = 24 ∧ 729 * 24 = 17496 ∧
    729 * 23 = 16767 := by
  norm_num

/-- First-contact interface: no contact below 24 and contact
    at 24 makes 24 the least contact depth, as a form. -/
theorem first_contact_form {contact : ℕ → Prop}
    (hneg : ∀ d, d < 24 → ¬ contact d)
    (h24 : contact 24) :
    contact 24 ∧ ∀ d, contact d → 24 ≤ d := by
  refine ⟨h24, fun d hd => by
    by_contra hlt
    exact hneg d (by omega) hd⟩

/-- Tariff monotonicity form: tariff at depth 24 bounded by
    tariff at 23 plus increment, composed with a bound. -/
theorem tariff_bound_form {t23 t24 increment bound : ℕ}
    (h : t24 ≤ t23 + increment)
    (hb : t23 + increment ≤ bound) :
    t24 ≤ bound :=
  le_trans h hb

/-- Signed-certificate interface: a certificate valid on all
    729 lifts from an explicit uniform hypothesis. -/
theorem certificate_form {valid : ℕ → Prop}
    (h : ∀ i, i < 729 → valid i) {i : ℕ} (hi : i < 729) :
    valid i :=
  h i hi

end CollatzConjecture.TritScreenContactCore
