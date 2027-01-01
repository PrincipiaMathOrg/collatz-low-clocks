import Mathlib.Tactic

-- 31-step lower distance, ninth staged slice
-- (lean-dc3552f33c67; eight prior LowerDistance slices landed).
-- Distinct exact arithmetic and checker interfaces with
-- hypotheses explicit.
-- NOT established: 31-step lower distance for normalized
-- (15,-5791591), forward/reverse search, exact invariant,
-- interval-envelope checker validation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceCheckerCore

theorem coordinate_checker_residues :
    5791591 % 101 = 49 ∧ 5791591 % 103 = 4 ∧
    5791591 % 107 = 2 ∧ 5791591 % 109 = 94 ∧
    5791591 % 113 = 2 ∧ 5791591 % 127 = 10 := by
  norm_num

theorem checker_arithmetic :
    31 = 15 + 16 ∧ 2 ^ 15 = 32768 ∧ 3 ^ 16 = 43046721 ∧
    15 * 16 = 240 := by
  norm_num

/-- Checker soundness form: checker acceptance plus the
    explicit soundness implication gives exclusion. -/
theorem checker_sound_form {accepts excluded : Prop}
    (hacc : accepts)
    (hsound : accepts → excluded) :
    excluded :=
  hsound hacc

/-- Interval envelope form: a point in an interval of radius
    r around a centre is within r, as a form. -/
theorem interval_envelope_form {x c r : ℤ}
    (h1 : c - r ≤ x) (h2 : x ≤ c + r) :
    c - r ≤ x ∧ x ≤ c + r :=
  ⟨h1, h2⟩

/-- Reverse-search agreement form: forward and reverse
    exclusions below 31 jointly, neither derived. -/
theorem search_agree_form {hit : ℕ → Prop}
    (hfwd : ∀ s, s < 31 → ¬ hit s)
    (hrev : ∀ s, s < 31 → ¬ hit s) :
    ∀ s, s < 31 → ¬ hit s :=
  hfwd

/-- Normalization form: scaled coordinate equality from an
    explicit scaling hypothesis. -/
theorem normalization_form {a b k : ℤ}
    (hk : k ≠ 0) (h : k * a = k * b) :
    a = b :=
  mul_left_cancel₀ hk h

end CollatzConjecture.LowerDistanceCheckerCore
