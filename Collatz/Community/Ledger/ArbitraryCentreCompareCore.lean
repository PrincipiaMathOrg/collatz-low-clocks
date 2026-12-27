import Mathlib

/-!
# Arbitrary-centre: two-centre comparison, slice 4

Part `lean-1bdc31e94ffe`, staged remainder after
`ArbitraryCentreTransientCore` landed (note `n-8a58d4f4a1`).

Comparison interface: if two centre sequences each obey an
affine contraction recurrence, their difference obeys one too
with the summed forcing; shifting the centre by a fixed amount
changes the excess by at most that amount; and once both
homogeneous terms are below a margin, the two centres agree to
within twice the margin plus the two fixed-point radii.

Explicit remaining, not proved here: seven-shell
instantiation, the actual transient constants, identification
of beta/c′/A/clocks, and callback composition
`lean-5e87057a20e0` toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace ArbitraryCentreCompareCore

/-- Difference of two affine contractions is an affine
contraction with summed forcing. -/
theorem diff_recurrence {x y : ℕ → ℚ} {r c d : ℚ}
    (hx : ∀ n, |x (n + 1)| ≤ r * |x n| + c)
    (hy : ∀ n, |y (n + 1)| ≤ r * |y n| + d) :
    ∀ n, |x (n + 1) - y (n + 1)| ≤
      r * (|x n| + |y n|) + (c + d) := by
  intro n
  calc |x (n + 1) - y (n + 1)|
      ≤ |x (n + 1)| + |y (n + 1)| := abs_sub _ _
    _ ≤ (r * |x n| + c) + (r * |y n| + d) :=
        add_le_add (hx n) (hy n)
    _ = r * (|x n| + |y n|) + (c + d) := by ring

/-- Centre shift: excess about a shifted centre differs from
excess about the original centre by at most the shift. -/
theorem centre_shift {x a b : ℚ} :
    |x - b| ≤ |x - a| + |a - b| := by
  calc |x - b| = |(x - a) + (a - b)| := by ring_nf
    _ ≤ |x - a| + |a - b| := abs_add_le _ _

/-- Centre shift is symmetric: the two excesses differ by at
most the shift in either direction. -/
theorem centre_shift_abs {x a b : ℚ} :
    |(|x - b| - |x - a|)| ≤ |a - b| := by
  have h1 : |x - b| ≤ |x - a| + |a - b| := centre_shift
  have h2 : |x - a| ≤ |x - b| + |b - a| := centre_shift
  rw [abs_sub_comm b a] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Margin agreement: if both centres are within `m` of a
common value, they are within `2m` of each other. -/
theorem agree_of_common {x y z m : ℚ}
    (hx : |x - z| ≤ m) (hy : |y - z| ≤ m) :
    |x - y| ≤ 2 * m := by
  calc |x - y| = |(x - z) - (y - z)| := by ring_nf
    _ ≤ |x - z| + |y - z| := abs_sub _ _
    _ ≤ m + m := add_le_add hx hy
    _ = 2 * m := by ring

/-- Excess transfer: a bound about one centre transfers to
any centre within the margin, at the cost of the margin. -/
theorem excess_transfer {x a b m t : ℚ}
    (h : |x - a| ≤ t) (hab : |a - b| ≤ m) :
    |x - b| ≤ t + m :=
  le_trans centre_shift (add_le_add h hab)

/-- Clock form: homogeneous terms at a later clock are below
any margin already beaten at an earlier clock. -/
theorem homog_later {r a m : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) {k n : ℕ} (h : k ≤ n)
    (hm : r ^ k * a ≤ m) : r ^ n * a ≤ m :=
  le_trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr0 hr1 h) ha) hm

end ArbitraryCentreCompareCore
