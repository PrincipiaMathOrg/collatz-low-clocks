import Mathlib.Tactic

-- Complete 729-trit negative screen, staged core
-- (lean-49a064f77e0f).
-- Exact lift/depth arithmetic from the part statement and
-- abstract negative-screen / first-positive-contact forms.
-- NOT established: signed first-hit/registration certificate
-- over the actual 729 lifts of V=114241740 mod 3^17, depth-23
-- binary -1 pole behaviour, WalletPoleOpenings contact at 24,
-- strict original tariff / cofinal registrations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreen729Core

theorem screen_arithmetic :
    729 = 3 ^ 6 ∧ 3 ^ 17 = 129140163 ∧
    114241740 < 3 ^ 17 ∧ 114241740 % 3 = 0 ∧
    23 < 24 ∧ 24 = 23 + 1 := by
  norm_num

/-- Depth trichotomy: a depth is inside the negative screen,
    exactly at first positive contact 24, or beyond. -/
theorem depth_trichotomy (d : ℕ) :
    d ≤ 23 ∨ d = 24 ∨ 24 < d := by omega

/-- Negative-screen exhaustion form: if every lift is
    negative through depth 23 and contacts by 24, each lift's
    first contact is exactly 24. -/
theorem first_contact_form {Lift : Type*}
    (firstContact : Lift → ℕ)
    (h24 : ∀ l, firstContact l ≤ 24)
    (h23 : ∀ l, ¬ firstContact l ≤ 23) (l : Lift) :
    firstContact l = 24 := by
  have h1 := h24 l
  have h2 := h23 l
  omega

/-- Lift-count form: 729 lifts split by sign keep the total,
    each side within 729. -/
theorem lift_split {a b : ℕ} (h : a + b = 729) :
    a ≤ 729 ∧ b ≤ 729 := by omega

/-- Residue form: the centre V lies in the mod 3^17 range and
    every lift congruent to V mod 3^17 reduced mod 3^17 is V. -/
theorem centre_residue (x : ℕ) (h : x % 3 ^ 17 = 114241740) :
    x % 129140163 = 114241740 := by
  norm_num at h ⊢
  exact h

end CollatzConjecture.TritScreen729Core
