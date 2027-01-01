import Mathlib.Tactic

-- 729-trit negative screen, second staged slice
-- (lean-49a064f77e0f; first slice TritScreen729Core landed
-- check d19f9fc06e2e4b148d6d3a683fd5c38f).
-- Exact lift/depth arithmetic from the part statement and
-- abstract registration/contact transfer forms.
-- NOT established: signed first-hit/registration certificate
-- over all 729 lifts to depth 23, WalletPoleOpenings contact
-- at 24, strict tariff, cofinal registrations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreenDepthCore

theorem screen_arithmetic :
    3 ^ 17 = 129140163 ∧ 114241740 % 3 = 0 ∧
    729 = 3 ^ 6 ∧ 23 < 24 := by
  norm_num

/-- Lift refinement form: each of 729 lifts splits into
    three at the next trit, giving 2187. -/
theorem lift_refinement : 729 * 3 = 2187 := by norm_num

/-- Registration form: every lift registered by depth 23
    gives registration at each named lift. -/
theorem registration_form {Lift : Type*}
    (registered : Lift → ℕ → Prop)
    (h : ∀ l, registered l 23) (l : Lift) :
    registered l 23 := h l

/-- Contact transfer form: negative screen through 23 plus
    positive contact at 24 gives the exact first-contact
    conjunction, as a form only. -/
theorem first_contact_conjunction
    {screen23 contact24 : Prop}
    (h1 : screen23) (h2 : contact24) :
    screen23 ∧ contact24 := ⟨h1, h2⟩

/-- Depth monotonicity form for registration. -/
theorem registration_mono {Lift : Type*}
    (registered : Lift → ℕ → Prop)
    (mono : ∀ l d e, d ≤ e → registered l d → registered l e)
    {l : Lift} (h : registered l 23) :
    registered l 24 := mono l 23 24 (by norm_num) h

end CollatzConjecture.TritScreenDepthCore
