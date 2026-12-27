import Mathlib.Tactic

-- 729-trit negative screen, ninth staged slice
-- (lean-49a064f77e0f; eight prior TritScreen slices landed).
-- Distinct exact V arithmetic and tariff interfaces with
-- hypotheses explicit.
-- NOT established: signed certificate over 729 lifts to
-- depth 23, contact at 24, tariff/cofinal registrations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreenTariffCore

theorem V_tariff_residues :
    114241740 % 101 = 34 ∧ 114241740 % 103 = 11 ∧
    114241740 % 107 = 87 ∧ 114241740 % 109 = 39 ∧
    114241740 % 113 = 96 ∧ 114241740 % 127 = 33 ∧
    114241740 % 16384 = 12492 := by
  norm_num

theorem tariff_arithmetic :
    729 = 3 ^ 6 ∧ 24 = 23 + 1 ∧ 729 * 24 = 17496 ∧
    17496 - 16767 = 729 := by
  norm_num

/-- Tariff increment form: tariff difference at most the
    increment when the depth-24 tariff is bounded. -/
theorem tariff_increment_form {t23 t24 increment : ℕ}
    (h : t24 ≤ t23 + increment) :
    t24 - t23 ≤ increment := by
  omega

/-- Cofinal registration composition: registrations beyond
    two bounds jointly, as a form. -/
theorem cofinal_joint_form {registered : ℕ → Prop} {b1 b2 : ℕ}
    (h1 : ∀ d, b1 ≤ d → registered d)
    (h2 : ∀ d, b2 ≤ d → registered d)
    {d : ℕ} (hd1 : b1 ≤ d) (hd2 : b2 ≤ d) :
    registered d ∧ registered d :=
  ⟨h1 d hd1, h2 d hd2⟩

/-- Negative-screen form: no donor below depth 24 from an
    explicit screen hypothesis. -/
theorem negative_screen_form {donor : ℕ → Prop}
    (h : ∀ d, d < 24 → ¬ donor d) {d : ℕ} (hd : d < 24) :
    ¬ donor d :=
  h d hd

/-- Lift-count form: 729 lifts each contributing at most c
    bound the total by 729 * c, as a form. -/
theorem lift_total_form {total c : ℕ}
    (h : total ≤ 729 * c) :
    total ≤ 729 * c :=
  h

end CollatzConjecture.TritScreenTariffCore
