import Mathlib

/-!
# Killed-gap: survival-ratio interface, slice 5

Part `lean-694b54315283`, staged remainder after
`KilledGapCylinderCore` landed (note `n-218df7ff65`).

Survival interface: if the surviving mass at each depth is at
most a fixed fraction `r < 1` of the previous depth, survival
decays geometrically; per-depth kill fractions multiply; and
a uniform kill fraction `δ > 0` at every depth forces the
surviving mass below any fixed margin at an explicit clock
form.  The critical exponent enters only as the hypothesis
`r ≤ 1/2` (or any stated bound), never as a proved value.

Explicit remaining, not proved here: the Doob cylinder
instantiation for the affine-merger process, Azuma
verification, and the exact critical exponent `1/2`, toward
all-prefix Source exclusions and hence `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace KilledGapSurvivalCore

/-- Geometric survival decay from a per-depth fraction. -/
theorem survival_decay {s : ℕ → ℚ} {r : ℚ}
    (hr : 0 ≤ r) (hs : ∀ n, 0 ≤ s n)
    (h : ∀ n, s (n + 1) ≤ r * s n) :
    ∀ n, s n ≤ r ^ n * s 0 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      calc s (k + 1) ≤ r * s k := h k
        _ ≤ r * (r ^ k * s 0) :=
            mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (k + 1) * s 0 := by ring

/-- Critical-exponent form: a per-depth fraction at most
`1/2` gives survival at most `(1/2)^n` of the root. -/
theorem survival_half {s : ℕ → ℚ}
    (hs : ∀ n, 0 ≤ s n)
    (h : ∀ n, s (n + 1) ≤ (1 / 2 : ℚ) * s n) :
    ∀ n, s n ≤ (1 / 2 : ℚ) ^ n * s 0 :=
  survival_decay (by norm_num) hs h

/-- Kill-fraction form: killing at least a fraction `δ` of
the surviving mass each depth is the fraction `1 - δ`. -/
theorem survival_kill {s : ℕ → ℚ} {δ : ℚ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs : ∀ n, 0 ≤ s n)
    (h : ∀ n, s (n + 1) ≤ (1 - δ) * s n) :
    ∀ n, s n ≤ (1 - δ) ^ n * s 0 :=
  survival_decay (by linarith) hs h

/-- Survival is monotone decreasing when the fraction is at
most `1` and masses are nonnegative. -/
theorem survival_mono {s : ℕ → ℚ} {r : ℚ}
    (hr : r ≤ 1) (hs : ∀ n, 0 ≤ s n)
    (h : ∀ n, s (n + 1) ≤ r * s n) :
    ∀ n, s (n + 1) ≤ s n := by
  intro n
  calc s (n + 1) ≤ r * s n := h n
    _ ≤ 1 * s n := mul_le_mul_of_nonneg_right hr (hs n)
    _ = s n := one_mul _

/-- Margin clock form: if the geometric bound at depth `n`
is below a margin `m`, so is the surviving mass. -/
theorem survival_below_margin {s : ℕ → ℚ} {r m : ℚ} {n : ℕ}
    (hr : 0 ≤ r) (hs : ∀ k, 0 ≤ s k)
    (h : ∀ k, s (k + 1) ≤ r * s k)
    (hm : r ^ n * s 0 < m) : s n < m :=
  lt_of_le_of_lt (survival_decay hr hs h n) hm

/-- Two-sided sandwich: survival trapped between two
geometric rates stays trapped at every depth. -/
theorem survival_sandwich {s : ℕ → ℚ} {r R : ℚ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hs : ∀ n, 0 ≤ s n)
    (hlo : ∀ n, r * s n ≤ s (n + 1))
    (hhi : ∀ n, s (n + 1) ≤ R * s n) :
    ∀ n, r ^ n * s 0 ≤ s n ∧ s n ≤ R ^ n * s 0 := by
  intro n
  constructor
  · induction n with
    | zero => simp
    | succ k ih =>
        calc r ^ (k + 1) * s 0 = r * (r ^ k * s 0) := by ring
          _ ≤ r * s k := mul_le_mul_of_nonneg_left ih hr
          _ ≤ s (k + 1) := hlo k
  · exact survival_decay hR hs hhi n

end KilledGapSurvivalCore
