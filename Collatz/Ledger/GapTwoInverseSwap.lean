import Collatz.Ledger.SignedSeventeenCommonContrast

/-! Fixed shortcut itineraries take a smaller normalized pair to the
larger pair in reverse order. A first difference of boundedness therefore
cannot lie in any of the certified ternary progressions. -/

namespace CollatzConjecture

open Function

/-- An eleven-step inverse swap across an entire ternary progression. -/
theorem shortcut_gapTwo_inverseSwapEleven (k : ℕ) :
    let z := 1025 + 6561 * k
    let w := 959 + 6144 * k
    w < z ∧ w % 3 = 2 ∧
      shortcutStep^[11] w = 9 * z + 2 ∧ shortcutStep^[11] (9 * w + 2) = z := by
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [show 959 + 6144 * k = 959 + 2 ^ 11 * (3 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[11] 959 = 9227 by decide,
      show shortcutSlope 11 959 = 3 ^ 9 by decide]
    ring
  · rw [show 9 * (959 + 6144 * k) + 2 = 8633 + 2 ^ 11 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[11] 8633 = 1025 by decide,
      show shortcutSlope 11 8633 = 3 ^ 5 by decide]
    ring

/-- A nineteen-step inverse swap across an entire ternary progression. -/
theorem shortcut_gapTwo_inverseSwapNineteen (k : ℕ) :
    let z := 5773193 + 14348907 * k
    let w := 632831 + 1572864 * k
    w < z ∧ w % 3 = 2 ∧
      shortcutStep^[19] w = 9 * z + 2 ∧ shortcutStep^[19] (9 * w + 2) = z := by
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [show 632831 + 1572864 * k = 632831 + 2 ^ 19 * (3 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[19] 632831 = 51958739 by decide,
      show shortcutSlope 19 632831 = 3 ^ 16 by decide]
    ring
  · rw [show 9 * (632831 + 1572864 * k) + 2 = 5695481 + 2 ^ 19 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[19] 5695481 = 5773193 by decide,
      show shortcutSlope 19 5695481 = 3 ^ 12 by decide]
    ring

/-- A second inverse swap with a different ternary valuation of the larger base. -/
theorem shortcut_gapTwo_inverseSwapTwentyFour (k : ℕ) :
    let z := 426200372 + 1162261467 * k
    let w := 18456575 + 50331648 * k
    w < z ∧ w % 3 = 2 ∧
      shortcutStep^[24] w = 9 * z + 2 ∧ shortcutStep^[24] (9 * w + 2) = z := by
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [show 18456575 + 50331648 * k = 18456575 + 2 ^ 24 * (3 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[24] 18456575 = 3835803350 by decide,
      show shortcutSlope 24 18456575 = 3 ^ 20 by decide]
    ring
  · rw [show 9 * (18456575 + 50331648 * k) + 2 =
        166109177 + 2 ^ 24 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[24] 166109177 = 426200372 by decide,
      show shortcutSlope 24 166109177 = 3 ^ 16 by decide]
    ring

private theorem inverseSwap_preservesContrast {z w n : ℕ}
    (hw : w < z) (hmod : w % 3 = 2)
    (hleft : shortcutStep^[n] w = 9 * z + 2)
    (hright : shortcutStep^[n] (9 * w + 2) = z)
    (hsmaller : ∀ a < z, a % 3 = 2 → (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2) := by
  have h₁ : HasBoundedOrbit w ↔ HasBoundedOrbit (9 * z + 2) :=
    hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0) (by simpa using hleft)
  have h₂ : HasBoundedOrbit (9 * w + 2) ↔ HasBoundedOrbit z :=
    hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0) (by simpa using hright)
  exact h₂.symm.trans ((hsmaller w hw hmod).symm.trans h₁)

/-- At the first unequal boundedness pair, none of the inverse-swap progressions
is possible. The smaller comparison has its two labels interchanged. -/
theorem gapTwo_inverseSwap_excluded_at_leastContrast {z : ℕ}
    (hcontrast : ¬ (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2)))
    (hsmaller : ∀ a < z, a % 3 = 2 → (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    z % 6561 ≠ 1025 ∧ z % 14348907 ≠ 5773193 ∧ z % 1162261467 ≠ 426200372 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hz : z = 1025 + 6561 * (z / 6561) := by omega
    obtain ⟨hw, hmod, hleft, hright⟩ := shortcut_gapTwo_inverseSwapEleven (z / 6561)
    rw [← hz] at hw hleft hright
    exact hcontrast (inverseSwap_preservesContrast hw hmod hleft hright hsmaller)
  · intro h
    have hz : z = 5773193 + 14348907 * (z / 14348907) := by omega
    obtain ⟨hw, hmod, hleft, hright⟩ := shortcut_gapTwo_inverseSwapNineteen (z / 14348907)
    rw [← hz] at hw hleft hright
    exact hcontrast (inverseSwap_preservesContrast hw hmod hleft hright hsmaller)
  · intro h
    have hz : z = 426200372 + 1162261467 * (z / 1162261467) := by omega
    obtain ⟨hw, hmod, hleft, hright⟩ := shortcut_gapTwo_inverseSwapTwentyFour (z / 1162261467)
    rw [← hz] at hw hleft hright
    exact hcontrast (inverseSwap_preservesContrast hw hmod hleft hright hsmaller)

/-- It suffices to prove the boundedness comparison off the three certified
progressions, assuming the comparison at smaller admissible starts. -/
theorem noDivergentOrbit_of_noRemainingLeastGapTwoContrast
    (hremaining : ∀ z : ℕ, z % 3 = 2 →
      z % 6561 ≠ 1025 → z % 14348907 ≠ 5773193 → z % 1162261467 ≠ 426200372 →
      (∀ a < z, a % 3 = 2 → (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) →
      (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2))) :
    NoDivergentOrbit := by
  classical
  by_contra hNo
  have hex : ∃ z : ℕ, z % 3 = 2 ∧ ¬ (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2)) := by
    by_contra hn
    apply hNo
    apply noDivergentOrbit_iff_nineMulAddTwo_bounded.mpr
    intro z hz hb
    by_contra hu
    exact hn ⟨z, hz, fun h => hu (h.mp hb)⟩
  let z := Nat.find hex
  have hz : z % 3 = 2 ∧ ¬ (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2)) :=
    Nat.find_spec hex
  have hsmaller : ∀ a < z, a % 3 = 2 → (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2)) := by
    intro a ha hm
    by_contra hc
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨hm, hc⟩)) ha
  obtain ⟨h₁, h₂, h₃⟩ := gapTwo_inverseSwap_excluded_at_leastContrast hz.2 hsmaller
  exact hz.2 (hremaining z hz.1 h₁ h₂ h₃ hsmaller)

#print axioms shortcut_gapTwo_inverseSwapEleven
#print axioms shortcut_gapTwo_inverseSwapNineteen
#print axioms shortcut_gapTwo_inverseSwapTwentyFour
#print axioms gapTwo_inverseSwap_excluded_at_leastContrast
#print axioms noDivergentOrbit_of_noRemainingLeastGapTwoContrast

end CollatzConjecture
