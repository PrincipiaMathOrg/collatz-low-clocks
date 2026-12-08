import Collatz.Ledger.GapTwoInverseSwap

namespace CollatzConjecture

open Function

private theorem bounded_iff_of_gapTwoChainEndpoint {a b n : ℕ}
    (h : shortcutStep^[n] a = b) : HasBoundedOrbit a ↔ HasBoundedOrbit b :=
  hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := n) (u := 0) (by simpa using h)

/-- Three smaller comparisons in the class 53 modulo 243. -/
theorem shortcut_gapTwo_chainFiftyThree (k : ℕ)
    (hsmaller : ∀ a < 53 + 243 * k, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit (53 + 243 * k) ↔ HasBoundedOrbit (9 * (53 + 243 * k) + 2) := by
  let z := 53 + 243 * k
  let a := 23 + 108 * k
  let b := 41 + 192 * k
  let c := 47 + 216 * k
  have ha : shortcutStep^[2] a = z := by
    dsimp only [a, z]
    rw [show 23 + 108 * k = 23 + 2 ^ 2 * (27 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 23 = 53 by decide, show shortcutSlope 2 23 = 3 ^ 2 by decide]
    ring
  have hab : shortcutStep^[4] (9 * b + 2) = 9 * a + 2 := by
    dsimp only [a, b]
    rw [show 9 * (41 + 192 * k) + 2 = 371 + 2 ^ 4 * (108 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 371 = 209 by decide,
      show shortcutSlope 4 371 = 3 ^ 2 by decide]
    ring
  have hb : shortcutStep^[3] b = c := by
    dsimp only [b, c]
    rw [show 41 + 192 * k = 41 + 2 ^ 3 * (24 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 41 = 47 by decide, show shortcutSlope 3 41 = 3 ^ 2 by decide]
    ring
  have hc : shortcutStep^[3] (9 * c + 2) = 9 * z + 2 := by
    dsimp only [c, z]
    rw [show 9 * (47 + 216 * k) + 2 = 425 + 2 ^ 3 * (243 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 425 = 479 by decide,
      show shortcutSlope 3 425 = 3 ^ 2 by decide]
    ring
  have hAa := hsmaller a (by dsimp [a]; omega) (by dsimp [a]; omega)
  have hBb := hsmaller b (by dsimp [b]; omega) (by dsimp [b]; omega)
  have hCc := hsmaller c (by dsimp [c]; omega) (by dsimp [c]; omega)
  have h₁ := bounded_iff_of_gapTwoChainEndpoint ha
  have h₂ := bounded_iff_of_gapTwoChainEndpoint hab
  have h₃ := bounded_iff_of_gapTwoChainEndpoint hb
  have h₄ := bounded_iff_of_gapTwoChainEndpoint hc
  exact h₁.symm.trans (hAa.trans (h₂.symm.trans (hBb.symm.trans (h₃.trans (hCc.trans h₄)))))

/-- Three smaller comparisons in the class 188 modulo 729. -/
theorem shortcut_gapTwo_chainOneEightyEight (k : ℕ)
    (hsmaller : ∀ a < 188 + 729 * k, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit (188 + 729 * k) ↔ HasBoundedOrbit (9 * (188 + 729 * k) + 2) := by
  let z := 188 + 729 * k
  let a := 167 + 648 * k
  let b := 98 + 384 * k
  let c := 74 + 288 * k
  have hbz : shortcutStep^[7] (9 * b + 2) = z := by
    dsimp only [b, z]
    rw [show 9 * (98 + 384 * k) + 2 = 884 + 2 ^ 7 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[7] 884 = 188 by decide,
      show shortcutSlope 7 884 = 3 ^ 3 by decide]
    ring
  have hbc : shortcutStep^[2] b = c := by
    dsimp only [b, c]
    rw [show 98 + 384 * k = 98 + 2 ^ 2 * (96 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 98 = 74 by decide, show shortcutSlope 2 98 = 3 by decide]
    ring
  have hca : shortcutStep^[2] (9 * c + 2) = a := by
    dsimp only [c, a]
    rw [show 9 * (74 + 288 * k) + 2 = 668 + 2 ^ 2 * (648 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 668 = 167 by decide,
      show shortcutSlope 2 668 = 1 by decide]
    ring
  have haz : shortcutStep^[3] (9 * a + 2) = 9 * z + 2 := by
    dsimp only [a, z]
    rw [show 9 * (167 + 648 * k) + 2 = 1505 + 2 ^ 3 * (729 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[3] 1505 = 1694 by decide,
      show shortcutSlope 3 1505 = 3 ^ 2 by decide]
    ring
  have hAa := hsmaller a (by dsimp [a]; omega) (by dsimp [a]; omega)
  have hBb := hsmaller b (by dsimp [b]; omega) (by dsimp [b]; omega)
  have hCc := hsmaller c (by dsimp [c]; omega) (by dsimp [c]; omega)
  have h₁ := bounded_iff_of_gapTwoChainEndpoint hbz
  have h₂ := bounded_iff_of_gapTwoChainEndpoint hbc
  have h₃ := bounded_iff_of_gapTwoChainEndpoint hca
  have h₄ := bounded_iff_of_gapTwoChainEndpoint haz
  exact h₁.symm.trans (hBb.symm.trans (h₂.trans (hCc.trans (h₃.trans (hAa.trans h₄)))))

/-- Three smaller comparisons in the class 503 modulo 2187. -/
theorem shortcut_gapTwo_chainFiveOhThree (k : ℕ)
    (hsmaller : ∀ a < 503 + 2187 * k, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit (503 + 2187 * k) ↔ HasBoundedOrbit (9 * (503 + 2187 * k) + 2) := by
  let z := 503 + 2187 * k
  let a := 44 + 192 * k
  let b := 176 + 768 * k
  let c := 353 + 1536 * k
  have hbz : shortcutStep^[8] (9 * b + 2) = z := by
    dsimp only [b, z]
    rw [show 9 * (176 + 768 * k) + 2 = 1586 + 2 ^ 8 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[8] 1586 = 503 by decide,
      show shortcutSlope 8 1586 = 3 ^ 4 by decide]
    ring
  have hba : shortcutStep^[2] b = a := by
    dsimp only [b, a]
    rw [show 176 + 768 * k = 176 + 2 ^ 2 * (192 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 176 = 44 by decide, show shortcutSlope 2 176 = 1 by decide]
    ring
  have hca : shortcutStep^[3] c = 9 * a + 2 := by
    dsimp only [c, a]
    rw [show 353 + 1536 * k = 353 + 2 ^ 3 * (192 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 353 = 398 by decide, show shortcutSlope 3 353 = 3 ^ 2 by decide]
    ring
  have hcz : shortcutStep^[9] (9 * c + 2) = 9 * z + 2 := by
    dsimp only [c, z]
    rw [show 9 * (353 + 1536 * k) + 2 = 3179 + 2 ^ 9 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[9] 3179 = 4529 by decide,
      show shortcutSlope 9 3179 = 3 ^ 6 by decide]
    ring
  have hAa := hsmaller a (by dsimp [a]; omega) (by dsimp [a]; omega)
  have hBb := hsmaller b (by dsimp [b]; omega) (by dsimp [b]; omega)
  have hCc := hsmaller c (by dsimp [c]; omega) (by dsimp [c]; omega)
  have h₁ := bounded_iff_of_gapTwoChainEndpoint hbz
  have h₂ := bounded_iff_of_gapTwoChainEndpoint hba
  have h₃ := bounded_iff_of_gapTwoChainEndpoint hca
  have h₄ := bounded_iff_of_gapTwoChainEndpoint hcz
  exact h₁.symm.trans (hBb.symm.trans (h₂.trans (hAa.trans (h₃.symm.trans (hCc.trans h₄)))))

/-- The three low-valuation classes cannot contain a first unequal pair. -/
theorem gapTwo_lowTernaryChains_excluded_at_leastContrast {z : ℕ}
    (hcontrast : ¬ (HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2)))
    (hsmaller : ∀ a < z, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    z % 243 ≠ 53 ∧ z % 729 ≠ 188 ∧ z % 2187 ≠ 503 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hz : z = 53 + 243 * (z / 243) := by omega
    have hb := shortcut_gapTwo_chainFiftyThree (z / 243)
      (fun a ha hm => hsmaller a (by omega) hm)
    rw [← hz] at hb
    exact hcontrast hb
  · intro h
    have hz : z = 188 + 729 * (z / 729) := by omega
    have hb := shortcut_gapTwo_chainOneEightyEight (z / 729)
      (fun a ha hm => hsmaller a (by omega) hm)
    rw [← hz] at hb
    exact hcontrast hb
  · intro h
    have hz : z = 503 + 2187 * (z / 2187) := by omega
    have hb := shortcut_gapTwo_chainFiveOhThree (z / 2187)
      (fun a ha hm => hsmaller a (by omega) hm)
    rw [← hz] at hb
    exact hcontrast hb

#print axioms shortcut_gapTwo_chainFiftyThree
#print axioms shortcut_gapTwo_chainOneEightyEight
#print axioms shortcut_gapTwo_chainFiveOhThree
#print axioms gapTwo_lowTernaryChains_excluded_at_leastContrast

end CollatzConjecture
