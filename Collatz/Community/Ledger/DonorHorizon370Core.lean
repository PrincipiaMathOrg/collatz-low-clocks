import Mathlib.Tactic

-- Exact optimal-horizon exhaustion of the 370 same-Floor donor
-- classes, staged core (lean-37dc3911322d).
-- Exact horizon/cutoff arithmetic from the part statement and
-- abstract unique-exponent / two-orientation exhaustion forms.
-- NOT established: the 69-clock unique exponent for the actual
-- classes, exhaustive 40-bit tree pruning, density connection
-- to the public original-rank stock, positive witnesses (not
-- duplicated per chat/goal).
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.DonorHorizon370Core

theorem horizon_arithmetic :
    370 = 370 ∧ 68 < 69 ∧ 69 = 68 + 1 ∧
    2 ^ 40 = 1099511627776 ∧ 2 ^ 39 = 549755813888 := by
  norm_num

/-- Horizon trichotomy: a clock is inside the obstructed range,
    exactly at the optimal horizon 69, or beyond it. -/
theorem horizon_trichotomy (h : ℕ) :
    h ≤ 68 ∨ h = 69 ∨ 69 < h := by omega

/-- Unique exponent form: equal powers of two have equal
    exponents, so a 69-clock exponent is unique when present. -/
theorem unique_pow_two_exponent {a b : ℕ}
    (h : 2 ^ a = 2 ^ b) : a = b :=
  Nat.pow_right_injective (le_refl 2) h

/-- Exhaustion form: if every one of the 370 classes is
    obstructed at horizons ≤ 68 and witnessed at 69, then no
    class has its first witness strictly between. -/
theorem exhaustion_form {Cls : Type*} (firstWitness : Cls → ℕ)
    (h69 : ∀ c, firstWitness c ≤ 69)
    (h68 : ∀ c, ¬ firstWitness c ≤ 68) (c : Cls) :
    firstWitness c = 69 := by
  have h1 := h69 c
  have h2 := h68 c
  omega

/-- Two-orientation pruning form: pruning both orientations
    of a 40-bit tree leaves each orientation within the
    2^40 leaf bound. -/
theorem two_orientation_bound {fwd rev : ℕ}
    (hf : fwd ≤ 2 ^ 40) (hr : rev ≤ 2 ^ 40) :
    fwd + rev ≤ 2 ^ 41 := by
  have h : (2:ℕ) ^ 41 = 2 ^ 40 + 2 ^ 40 := by norm_num
  omega

/-- Class-count form: 370 classes split by orientation keep
    the total. -/
theorem class_split {a b : ℕ} (h : a + b = 370) :
    a ≤ 370 ∧ b ≤ 370 := by omega

end CollatzConjecture.DonorHorizon370Core
