import Collatz.Ledger.GapTwoInverseSwap

/-! Three smaller comparisons transport boundedness across an entire
ternary neighborhood of minus one, using the two signed cycle slopes. -/

namespace CollatzConjecture

open Function

/-- Three admissible smaller comparisons and four finite paths link the
two ends of the original comparison for every base equal to minus one modulo 81. -/
theorem shortcut_gapTwo_ternaryCenter (k : ℕ) :
    let z := 80 + 81 * k
    let a := 53 + 54 * k
    let b := 47 + 48 * k
    let c := 71 + 72 * k
    a < z ∧ a % 3 = 2 ∧ b < z ∧ b % 3 = 2 ∧ c < z ∧ c % 3 = 2 ∧
      shortcutStep^[1] a = z ∧ shortcutStep^[1] b = c ∧
      shortcutStep^[3] (9 * b + 2) = 9 * a + 2 ∧ shortcutStep^[3] (9 * c + 2) = 9 * z + 2 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [show 53 + 54 * k = 53 + 2 ^ 1 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[1] 53 = 80 by decide,
      show shortcutSlope 1 53 = 3 by decide]
    ring
  · rw [show 47 + 48 * k = 47 + 2 ^ 1 * (24 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[1] 47 = 71 by decide,
      show shortcutSlope 1 47 = 3 by decide]
    ring
  · rw [show 9 * (47 + 48 * k) + 2 = 425 + 2 ^ 3 * (54 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 425 = 479 by decide,
      show shortcutSlope 3 425 = 9 by decide]
    ring
  · rw [show 9 * (71 + 72 * k) + 2 = 641 + 2 ^ 3 * (81 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 641 = 722 by decide,
      show shortcutSlope 3 641 = 9 by decide]
    ring

private theorem gapTwoTernaryCenter_endpoint {a b n : ℕ} (h : shortcutStep^[n] a = b) :
    HasBoundedOrbit a ↔ HasBoundedOrbit b :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0) (by simpa using h)

/-- A least unequal affine boundedness pair cannot lie in the full
ternary center. The proof uses three smaller comparisons and no restriction
on the two original forward paths. -/
theorem gapTwo_ternaryCenter_boundedness {z : ℕ} (hdiv : 81 ∣ z + 1)
    (hsmaller : ∀ a < z, a % 3 = 2 → (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2) := by
  have hm : (z + 1) % 81 = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hz : z = 80 + 81 * (z / 81) := by omega
  obtain ⟨ha, ham, hb, hbm, hc, hcm, haz, hbc, hba, hcz⟩ := shortcut_gapTwo_ternaryCenter (z / 81)
  rw [← hz] at ha hb hc haz hcz
  calc
    HasBoundedOrbit z ↔ _ := (gapTwoTernaryCenter_endpoint haz).symm
    _ ↔ _ := hsmaller _ ha ham
    _ ↔ _ := (gapTwoTernaryCenter_endpoint hba).symm
    _ ↔ _ := (hsmaller _ hb hbm).symm
    _ ↔ _ := gapTwoTernaryCenter_endpoint hbc
    _ ↔ _ := hsmaller _ hc hcm
    _ ↔ HasBoundedOrbit (9 * z + 2) := gapTwoTernaryCenter_endpoint hcz

/-- Excluding divergence reduces to ternary valuations one through three.
The earlier eleven-step progression is also excluded. -/
theorem noDivergentOrbit_of_noRemainingGapTwoCenter
    (hremaining : ∀ z : ℕ, z % 3 = 2 → ¬ 81 ∣ z + 1 → z % 6561 ≠ 1025 →
      (∀ a < z, a % 3 = 2 → (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) →
      (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2))) :
    NoDivergentOrbit := by
  refine noDivergentOrbit_of_noRemainingLeastGapTwoContrast ?_
  intro z hz h₁ _ _ hsmaller
  by_cases hdiv : 81 ∣ z + 1
  · exact gapTwo_ternaryCenter_boundedness hdiv hsmaller
  · exact hremaining z hz hdiv h₁ hsmaller

#print axioms shortcut_gapTwo_ternaryCenter
#print axioms gapTwo_ternaryCenter_boundedness
#print axioms noDivergentOrbit_of_noRemainingGapTwoCenter

end CollatzConjecture
