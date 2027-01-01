import Mathlib

/-!
# Arbitrary-centre: excess margin interface, slice 5

Part `lean-1bdc31e94ffe`, staged remainder after
`ArbitraryCentreCompareCore` landed (note `n-83524554bf`).

Excess interface: an adjusted excess at least a margin `m`
stays positive after any centre shift smaller than `m`; two
excesses above the margin cannot cancel below it; and the
exceptional-equation form determines the slope uniquely when
its coefficient is nonzero.  The margin value itself enters
only as a hypothesis, never as a proved constant.

Explicit remaining, not proved here: seven-shell
instantiation, the actual excess constant, identification of
beta/c′/A/clocks, and callback composition
`lean-5e87057a20e0` toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace ArbitraryCentreMarginCore

/-- Excess above a margin stays positive after a smaller
centre shift. -/
theorem excess_pos_after_shift {e m s : ℚ}
    (he : m ≤ e) (hs : s < m) : 0 < e - s := by linarith

/-- Excess above a margin, shifted by at most half the
margin, stays above half the margin. -/
theorem excess_half_after_shift {e m s : ℚ}
    (he : m ≤ e) (hs : s ≤ m / 2) : m / 2 ≤ e - s := by
  linarith

/-- Two excesses above the margin sum above twice it. -/
theorem excess_add {e f m : ℚ} (he : m ≤ e) (hf : m ≤ f) :
    2 * m ≤ e + f := by linarith

/-- Exceptional equation determines the slope uniquely when
the coefficient is nonzero. -/
theorem exceptional_unique {a b beta beta' : ℚ}
    (ha : a ≠ 0) (h : a * beta = b) (h' : a * beta' = b) :
    beta = beta' := by
  have h2 : a * beta = a * beta' := by rw [h, h']
  exact mul_left_cancel₀ ha h2

/-- Exceptional equation with zero coefficient forces the
constant to vanish for any solution to exist. -/
theorem exceptional_zero_coeff {b beta : ℚ}
    (h : (0 : ℚ) * beta = b) : b = 0 := by
  simpa using h.symm

/-- Margin impossibility: excess at least a positive margin
cannot also be at most zero. -/
theorem margin_impossible {e m : ℚ}
    (hm : 0 < m) (he : m ≤ e) (h0 : e ≤ 0) : False := by
  linarith

/-- Excess scaling by a positive factor. -/
theorem excess_scale {e m k : ℚ}
    (hk : 0 < k) (he : m ≤ e) : k * m ≤ k * e :=
  mul_le_mul_of_nonneg_left he (le_of_lt hk)

end ArbitraryCentreMarginCore
