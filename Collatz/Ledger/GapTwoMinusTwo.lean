import Collatz.Ledger.GapTwoInverseSwap

namespace CollatzConjecture

open Function

private theorem bounded_iff_of_gapTwoMinusTwoEndpoint {a b n : ℕ}
    (h : shortcutStep^[n] a = b) : HasBoundedOrbit a ↔ HasBoundedOrbit b :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := n) (u := 0) (by simpa using h)

/-- Two smaller comparisons cover the minus-two class modulo 32. The first
donor is odd. -/
theorem gapTwo_minusTwo_of_smaller (k : ℕ)
    (hsmaller : ∀ a < 30 + 32 * k, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit (30 + 32 * k) ↔ HasBoundedOrbit (9 * (30 + 32 * k) + 2) := by
  let z := 30 + 32 * k
  let w := 23 + 24 * k
  let v := 26 + 27 * k
  let common := 80 + 81 * k
  have hz : shortcutStep^[5] z = common := by
    dsimp only [z, common]
    rw [show 30 + 32 * k = 30 + 2 ^ 5 * k by ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 30 = 80 by decide,
      show shortcutSlope 5 30 = 3 ^ 4 by decide]
    ring
  have hw : shortcutStep^[3] w = common := by
    dsimp only [w, common]
    rw [show 23 + 24 * k = 23 + 2 ^ 3 * (3 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 23 = 80 by decide,
      show shortcutSlope 3 23 = 3 ^ 3 by decide]
    ring
  have hwv : shortcutStep^[3] (9 * w + 2) = 9 * v + 2 := by
    dsimp only [w, v]
    rw [show 9 * (23 + 24 * k) + 2 = 209 + 2 ^ 3 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 209 = 236 by decide,
      show shortcutSlope 3 209 = 3 ^ 2 by decide]
    ring
  have hv : shortcutStep^[5] (9 * z + 2) = v := by
    dsimp only [z, v]
    rw [show 9 * (30 + 32 * k) + 2 = 272 + 2 ^ 5 * (9 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 272 = 26 by decide,
      show shortcutSlope 5 272 = 3 by decide]
    ring
  have hwSmall := hsmaller w (by dsimp [w]; omega) (by dsimp [w]; omega)
  have hvSmall := hsmaller v (by dsimp [v]; omega) (by dsimp [v]; omega)
  exact (bounded_iff_of_gapTwoMinusTwoEndpoint hz).trans
    ((bounded_iff_of_gapTwoMinusTwoEndpoint hw).symm.trans
      (hwSmall.trans ((bounded_iff_of_gapTwoMinusTwoEndpoint hwv).trans
        (hvSmall.symm.trans (bounded_iff_of_gapTwoMinusTwoEndpoint hv).symm))))

theorem gapTwo_minusTwo_excluded_at_leastContrast {z : ℕ}
    (hcontrast : ¬ (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2)))
    (hsmaller : ∀ a < z, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) : z % 32 ≠ 30 := by
  intro h
  have heq : z = 30 + 32 * (z / 32) := by omega
  have hc := gapTwo_minusTwo_of_smaller (z / 32)
    (fun a ha hm => hsmaller a (by omega) hm)
  rw [← heq] at hc
  exact hcontrast hc

#print axioms gapTwo_minusTwo_of_smaller
#print axioms gapTwo_minusTwo_excluded_at_leastContrast

end CollatzConjecture
