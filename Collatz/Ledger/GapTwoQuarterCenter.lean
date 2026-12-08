import Collatz.Ledger.SignedSeventeenCommonContrast

/-! Two smaller comparisons connect the gap-two arms on the progression
centered at the rational signed parameter `-1/4`. -/

namespace CollatzConjecture

open Function

/-- The fixed shortcut histories connect both arms by two smaller comparisons. -/
theorem shortcut_gapTwo_quarterCenter_chain (k : ℕ) :
    let z := 871696100 + 3486784401 * k
    let a := 644972528 + 2579890176 * k
    let b := 805306310 + 3221225472 * k
    a < z ∧ b < z ∧ a % 3 = 2 ∧ b % 3 = 2 ∧
      shortcutStep^[17] a = z ∧
      shortcutStep^[17] (9 * a + 2) = shortcutStep^[30] (9 * b + 2) ∧
      shortcutStep^[30] b = 9 * z + 2 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [show 644972528 + 2579890176 * k = 644972528 + 2 ^ 17 * (3 ^ 9 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[17] 644972528 = 871696100 by decide,
      show shortcutSlope 17 644972528 = 3 ^ 11 by decide]
    ring
  · rw [show 9 * (644972528 + 2579890176 * k) + 2 =
        5804752754 + 2 ^ 17 * (3 ^ 11 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[17] 5804752754 = 10761680 by decide,
      show shortcutSlope 17 5804752754 = 3 ^ 5 by decide,
      show 9 * (805306310 + 3221225472 * k) + 2 =
        7247756792 + 2 ^ 30 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[30] 7247756792 = 10761680 by decide,
      show shortcutSlope 30 7247756792 = 3 ^ 13 by decide]
    ring
  · rw [show 805306310 + 3221225472 * k = 805306310 + 2 ^ 30 * (3 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[30] 805306310 = 7845264902 by decide,
      show shortcutSlope 30 805306310 = 3 ^ 21 by decide]
    ring

private theorem quarterCenter_parameter {z r : ℕ} (hdiv : 4 * r + 1 ∣ 4 * z + 1) :
    ∃ k : ℕ, z = r + (4 * r + 1) * k := by
  obtain ⟨q, hq⟩ := hdiv
  have hlinear : 4 * z + 1 = 4 * (r * q) + q := by rw [hq]; ring
  let k := q / 4
  have hmod : q % 4 = 1 := by omega
  have hsplit : q = 1 + 4 * k := by
    have h := Nat.mod_add_div q 4
    rw [hmod] at h
    exact h.symm
  have hzeq : 4 * z + 1 = 4 * (r + (4 * r + 1) * k) + 1 := by
    rw [hq, hsplit]
    ring
  exact ⟨k, by omega⟩

private theorem quarterCenter_iff_of_shortcutChain {z a b t u : ℕ}
    (hza : a < z) (hzb : b < z) (hma : a % 3 = 2) (hmb : b % 3 = 2)
    (hleft : shortcutStep^[t] a = z)
    (hmid : shortcutStep^[t] (9 * a + 2) = shortcutStep^[u] (9 * b + 2))
    (hright : shortcutStep^[u] b = 9 * z + 2)
    (hsmaller : ∀ a < z, a % 3 = 2 → (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2) := by
  have hzaB : HasBoundedOrbit a ↔ HasBoundedOrbit z :=
    hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := t) (u := 0)
      (by simpa only [Function.iterate_zero, id_eq] using hleft)
  have habB : HasBoundedOrbit (9 * a + 2) ↔ HasBoundedOrbit (9 * b + 2) :=
    hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := t) (u := u) hmid
  have hbzB : HasBoundedOrbit b ↔ HasBoundedOrbit (9 * z + 2) :=
    hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := u) (u := 0)
      (by simpa only [Function.iterate_zero, id_eq] using hright)
  exact hzaB.symm.trans ((hsmaller a hza hma).trans
    (habB.trans ((hsmaller b hzb hmb).symm.trans hbzB)))

/-- A least unequal boundedness pair cannot have `3^20 ∣ 4*z+1`. -/
theorem gapTwo_quarterCenter_iff_of_smaller {z : ℕ} (hdiv : 3 ^ 20 ∣ 4 * z + 1)
    (hsmaller : ∀ a < z, a % 3 = 2 → (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2) := by
  have hp : (3 : ℕ) ^ 20 = 4 * 871696100 + 1 := by norm_num
  rw [hp] at hdiv
  obtain ⟨k, hz⟩ := quarterCenter_parameter hdiv
  rw [show 4 * (871696100 : ℕ) + 1 = 3486784401 by decide] at hz
  subst z
  obtain ⟨hza, hzb, hma, hmb, hza', hab', hbz'⟩ := shortcut_gapTwo_quarterCenter_chain k
  exact quarterCenter_iff_of_shortcutChain (t := 17) (u := 30)
    hza hzb hma hmb hza' hab' hbz' hsmaller

#print axioms shortcut_gapTwo_quarterCenter_chain
#print axioms gapTwo_quarterCenter_iff_of_smaller

end CollatzConjecture

