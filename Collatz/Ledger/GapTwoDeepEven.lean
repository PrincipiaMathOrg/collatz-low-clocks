import Collatz.Ledger.GapTwoInverseSwap

namespace CollatzConjecture

open Function

private theorem bounded_iff_of_gapTwoEvenEndpoint {a b n : ℕ}
    (h : shortcutStep^[n] a = b) : HasBoundedOrbit a ↔ HasBoundedOrbit b :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := n) (u := 0) (by simpa using h)

/-- Three smaller even comparisons cover the zero class modulo 2^18. -/
theorem gapTwo_deepEven_of_smaller (k : ℕ) (hz : (262144 * k) % 3 = 2)
    (hsmaller : ∀ a < 262144 * k, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit (262144 * k) ↔ HasBoundedOrbit (9 * (262144 * k) + 2) := by
  let z := 262144 * k
  let w₀ := 65536 * k
  let w₁ := 2 + 248832 * k
  let w₂ := 2 + 209952 * k
  let endpoint := 2 + 177147 * k
  have hk : 0 < k := by omega
  have hleft : shortcutStep^[2] z = w₀ := by
    dsimp only [z, w₀]
    rw [show 262144 * k = 0 + 2 ^ 2 * (65536 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 0 = 0 by decide,
      show shortcutSlope 2 0 = 1 by decide]
    ring
  have h₀₁ : shortcutStep^[6] (9 * w₀ + 2) = w₁ := by
    dsimp only [w₀, w₁]
    rw [show 9 * (65536 * k) + 2 = 2 + 2 ^ 6 * (9216 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[6] 2 = 2 by decide,
      show shortcutSlope 6 2 = 3 ^ 3 by decide]
    ring
  have h₁₂ : shortcutStep^[5] (9 * w₁ + 2) = w₂ := by
    dsimp only [w₁, w₂]
    rw [show 9 * (2 + 248832 * k) + 2 = 20 + 2 ^ 5 * (69984 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 20 = 2 by decide,
      show shortcutSlope 5 20 = 3 by decide]
    ring
  have h₂e : shortcutStep^[5] (9 * w₂ + 2) = endpoint := by
    dsimp only [w₂, endpoint]
    rw [show 9 * (2 + 209952 * k) + 2 = 20 + 2 ^ 5 * (59049 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[5] 20 = 2 by decide,
      show shortcutSlope 5 20 = 3 by decide]
    ring
  have hright : shortcutStep^[18] (9 * z + 2) = endpoint := by
    dsimp only [z, endpoint]
    rw [show 9 * (262144 * k) + 2 = 2 + 2 ^ 18 * (9 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[18] 2 = 2 by decide,
      show shortcutSlope 18 2 = 3 ^ 9 by decide]
    ring
  have hw₀ := hsmaller w₀ (by dsimp [w₀]; omega) (by dsimp [w₀]; omega)
  have hw₁ := hsmaller w₁ (by dsimp [w₁]; omega) (by dsimp [w₁]; omega)
  have hw₂ := hsmaller w₂ (by dsimp [w₂]; omega) (by dsimp [w₂]; omega)
  exact (bounded_iff_of_gapTwoEvenEndpoint hleft).trans
    (hw₀.trans ((bounded_iff_of_gapTwoEvenEndpoint h₀₁).trans
      (hw₁.trans ((bounded_iff_of_gapTwoEvenEndpoint h₁₂).trans
        (hw₂.trans ((bounded_iff_of_gapTwoEvenEndpoint h₂e).trans
          (bounded_iff_of_gapTwoEvenEndpoint hright).symm))))))

/-- A first unequal comparison among admissible bases avoids the zero
class modulo 2^18. -/
theorem gapTwo_deepEven_excluded_at_leastContrast {z : ℕ} (hz : z % 3 = 2)
    (hcontrast : ¬ (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2)))
    (hsmaller : ∀ a < z, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    z % 262144 ≠ 0 := by
  intro h
  have heq : z = 262144 * (z / 262144) := by omega
  have hb := gapTwo_deepEven_of_smaller (z / 262144) (by omega)
    (fun a ha hm => hsmaller a (by omega) hm)
  rw [← heq] at hb
  exact hcontrast hb

#print axioms gapTwo_deepEven_of_smaller
#print axioms gapTwo_deepEven_excluded_at_leastContrast

end CollatzConjecture
