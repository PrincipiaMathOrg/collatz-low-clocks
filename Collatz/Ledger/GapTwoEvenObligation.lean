import Collatz.Ledger.ShortcutRepresentatives

/-! Exact forms of the remaining even-base boundedness comparison. -/

namespace CollatzConjecture

open Function

private theorem gapTwoEven_bounded_congr {a b n : ℕ} (h : shortcutStep^[n] a = b) :
    HasBoundedOrbit a ↔ HasBoundedOrbit b :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0) (by simpa only [iterate_zero, id_eq] using h)

/-- One shortcut on each arm expresses the even-base comparison as the
comparison of `u` with `9*u+1`. -/
theorem gapTwo_even_iff_half (u : ℕ) :
    (HasBoundedOrbit (2 * u) ↔ HasBoundedOrbit (9 * (2 * u) + 2)) ↔
      (HasBoundedOrbit u ↔ HasBoundedOrbit (9 * u + 1)) := by
  have hL : shortcutStep^[1] (2 * u) = u := by
    simp only [iterate_one, shortcutStep, Nat.even_iff]
    have hp : (2 * u) % 2 = 0 := by omega
    simp only [ite_eq_left hp]
    omega
  have hR : shortcutStep^[1] (9 * (2 * u) + 2) = 9 * u + 1 := by
    simp only [iterate_one, shortcutStep, Nat.even_iff]
    have hp : (9 * (2 * u) + 2) % 2 = 0 := by omega
    simp only [ite_eq_left hp]
    omega
  constructor
  · intro h
    exact (gapTwoEven_bounded_congr hL).symm.trans (h.trans (gapTwoEven_bounded_congr hR))
  · intro h
    exact (gapTwoEven_bounded_congr hL).trans (h.trans (gapTwoEven_bounded_congr hR).symm)

/-- When the even base has exactly one factor of two, its remaining
boundedness comparison is exactly the tripling comparison. -/
theorem gapTwo_even_iff_tripling_of_odd {u : ℕ} (hu : Odd u) :
    (HasBoundedOrbit (2 * u) ↔ HasBoundedOrbit (9 * (2 * u) + 2)) ↔
      (HasBoundedOrbit u ↔ HasBoundedOrbit (3 * u)) := by
  have hu₂ := Nat.odd_iff.mp hu
  have ha : (3 * u) % 2 ≠ 0 := by omega
  have hb : (9 * u + 1) % 2 = 0 := by omega
  have h : shortcutStep^[1] (3 * u) = shortcutStep^[1] (9 * u + 1) := by
    simp only [iterate_one, shortcutStep, Nat.even_iff, ite_eq_right ha, ite_eq_left hb]
    have he : 3 * (3 * u) + 1 = 9 * u + 1 := by omega
    rw [he]
  have hbnd := hasBoundedOrbit_iff_of_commonShortcutEndpoint h
  rw [gapTwo_even_iff_half, hbnd]

/-- The two residual starting labels are four-step images of adjacent
integers. This identifies exactly which adjacent coalescence estimate
can supply a density bound for the even-base mismatch set. -/
theorem shortcut_gapTwo_even_adjacent (u : ℕ) :
    shortcutStep^[4] (16 * u) = u ∧ shortcutStep^[4] (16 * u + 1) = 9 * u + 1 := by
  constructor
  · rw [show 16 * u = 0 + 2 ^ 4 * u by ring, shortcutIterate_add_pow,
      show shortcutStep^[4] 0 = 0 by decide, show shortcutSlope 4 0 = 1 by decide]
    simp
  · rw [show 16 * u + 1 = 1 + 2 ^ 4 * u by ring, shortcutIterate_add_pow,
      show shortcutStep^[4] 1 = 1 by decide, show shortcutSlope 4 1 = 9 by decide]
    omega

#print axioms gapTwo_even_iff_half
#print axioms gapTwo_even_iff_tripling_of_odd
#print axioms shortcut_gapTwo_even_adjacent

end CollatzConjecture
