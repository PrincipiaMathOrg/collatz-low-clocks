import Mathlib

/-!
# Arbitrary-centre: transient/margin composition, slice 7

Part `lean-1bdc31e94ffe`, staged remainder after the
seven-shell slice.  Composition interface: a transient term
decaying geometrically eventually drops below half the
margin, after which excess above the margin stays above
half the margin; shell total and margin compose over the
seven shells.  Concrete constants are not proved here.

Explicit remaining, not proved here: seven-shell
instantiation, the actual excess constant, identification
of beta/c′/A/clocks, and callback composition
`lean-5e87057a20e0` toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace ArbitraryCentreComposeCore

/-- Transient decay eventually below half the margin. -/
theorem transient_below_half {r x m : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hx : 0 < x) (hm : 0 < m) :
    ∃ n : ℕ, r ^ n * x < m / 2 := by
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one (div_pos (by linarith : (0:ℝ) < m / 2) hx) hr1
  refine ⟨n, ?_⟩
  have h := (lt_div_iff₀ hx).mp hn
  linarith [h]

/-- Excess above margin minus a transient below half the
margin stays above half the margin. -/
theorem excess_after_transient {e m t : ℝ} (he : m ≤ e)
    (ht : t < m / 2) : m / 2 < e - t := by linarith

/-- Seven shells, each excess at least margin minus a
common transient below half margin: total above `7*m/2`. -/
theorem seven_shell_transient {e : ℕ → ℝ} {m t : ℝ}
    (ht : t < m / 2)
    (he : ∀ i ∈ Finset.range 7, m - t ≤ e i) :
    7 * (m / 2) < ∑ i ∈ Finset.range 7, e i := by
  have h : ∑ _i ∈ Finset.range 7, (m - t)
      ≤ ∑ i ∈ Finset.range 7, e i := Finset.sum_le_sum he
  simp at h
  linarith

/-- Margin composition over two centres: excess above the
larger margin is above the smaller. -/
theorem margin_mono {e m₁ m₂ : ℝ} (h : m₁ ≤ m₂) (he : m₂ ≤ e) :
    m₁ ≤ e := le_trans h he

/-- Transient halving: two halvings quarter the transient. -/
theorem transient_quarter (x : ℝ) : x / 2 / 2 = x / 4 := by ring

end ArbitraryCentreComposeCore
