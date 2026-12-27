import Mathlib.Tactic

-- 729-trit negative screen, seventh staged slice
-- (lean-49a064f77e0f; six prior TritScreen slices landed).
-- Distinct exact V arithmetic and donor interfaces with
-- hypotheses explicit.
-- NOT established: signed certificate over 729 lifts to
-- depth 23, contact at 24, tariff/cofinal registrations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreenDonorCore

theorem V_donor_residues :
    114241740 % 37 = 22 ∧ 114241740 % 41 = 37 ∧
    114241740 % 43 = 28 ∧ 114241740 % 47 = 15 ∧
    114241740 % 53 = 28 ∧ 114241740 % 59 = 40 ∧
    114241740 % 61 = 25 ∧ 114241740 % 4096 = 204 := by
  norm_num

theorem lift_donor_counts :
    729 * 729 = 531441 ∧ 531441 = 3 ^ 12 ∧
    24 * 729 = 17496 := by
  norm_num

/-- Donor interface: screen-negative to depth 23 plus
    contact at 24 gives a donor at depth 24, as a form with
    the donor implication explicit. -/
theorem donor_form {screenNeg contact24 donor : Prop}
    (hneg : screenNeg) (hcontact : contact24)
    (himp : screenNeg → contact24 → donor) :
    donor :=
  himp hneg hcontact

/-- Cofinal registration interface: registrations at every
    depth beyond some bound, as a form. -/
theorem cofinal_form {registered : ℕ → Prop} {bound : ℕ}
    (h : ∀ d, bound ≤ d → registered d) {d : ℕ}
    (hd : bound ≤ d) :
    registered d :=
  h d hd

/-- Precision-cost interface: cost at depth 24 bounded by
    the depth-23 cost plus one explicit increment. -/
theorem precision_cost_form {cost23 cost24 increment : ℕ}
    (h : cost24 ≤ cost23 + increment) :
    cost24 - cost23 ≤ increment := by
  omega

end CollatzConjecture.TritScreenDonorCore
