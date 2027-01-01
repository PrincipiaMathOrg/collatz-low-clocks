import Mathlib

/-!
# Arbitrary-centre: seven-shell interface, slice 6

Part `lean-1bdc31e94ffe`, staged remainder after
`ArbitraryCentreMarginCore` landed (note `n-fc425d55c9`).

Seven-shell interface: seven shells each carrying excess at
least a margin `m` carry total excess at least `7 * m`;
centre shifts compose additively and positivity survives a
composed shift below the margin; the shell index set has
seven elements with indices below seven.  Which concrete
shells these are is not proved here.

Explicit remaining, not proved here: seven-shell
instantiation, the actual excess constant, identification of
beta/c′/A/clocks, and callback composition
`lean-5e87057a20e0` toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace ArbitraryCentreShellCore

/-- Seven shells each at least the margin carry total
excess at least seven margins. -/
theorem seven_shell_total {e : ℕ → ℝ} {m : ℝ}
    (he : ∀ i ∈ Finset.range 7, m ≤ e i) :
    7 * m ≤ ∑ i ∈ Finset.range 7, e i := by
  have h : ∑ _i ∈ Finset.range 7, m ≤ ∑ i ∈ Finset.range 7, e i :=
    Finset.sum_le_sum he
  simpa using h

/-- Centre shifts compose additively. -/
theorem shift_compose (e s t : ℚ) : e - (s + t) = (e - s) - t := by
  ring

/-- Excess above the margin stays positive after a composed
shift still below the margin. -/
theorem shift_compose_pos {e m s t : ℚ} (he : m ≤ e)
    (hst : s + t < m) : 0 < e - (s + t) := by linarith

/-- The shell index set has seven elements. -/
theorem shell_card : (Finset.range 7).card = 7 := Finset.card_range 7

/-- Shell indices are below seven. -/
theorem shell_index_lt {i : ℕ} (hi : i ∈ Finset.range 7) : i < 7 :=
  Finset.mem_range.mp hi

/-- Average shell excess at least the margin when the total
is at least seven margins. -/
theorem shell_average {total m : ℝ} (h : 7 * m ≤ total) :
    m ≤ total / 7 := by linarith

/-- One shell below the margin forces another above it when
the total reaches seven margins, in two-shell form. -/
theorem shell_compensate {a b m : ℝ} (h : 2 * m ≤ a + b)
    (ha : a < m) : m < b := by linarith

end ArbitraryCentreShellCore
