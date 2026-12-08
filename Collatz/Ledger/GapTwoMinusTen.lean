import Collatz.Ledger.GapTwoTernaryCenter

/-! A paired return from the even base of the deep minus-five tripling comparison. -/

namespace CollatzConjecture

open Function

/-- The deeper lift has two explicit, swapped endpoints after eight shortcuts. -/
theorem shortcut_gapTwo_minusTen_afterEight {m : ℕ} (hm : 0 < m) :
    shortcutStep^[8] (256 * m - 10) = 9 * (27 * m - 1) + 2 ∧
      shortcutStep^[8] (9 * (256 * m - 10) + 2) = 27 * m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hc : 256 * k.succ - 10 = 246 + 2 ^ 8 * k := by omega
  constructor
  · rw [hc, shortcutIterate_add_pow, show shortcutStep^[8] 246 = 236 by decide,
      show shortcutSlope 8 246 = 243 by decide]
    omega
  · rw [hc, show 9 * (246 + 2 ^ 8 * k) + 2 = 2216 + 2 ^ 8 * (9 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[8] 2216 = 26 by decide,
      show shortcutSlope 8 2216 = 3 by decide]
    omega

/-- The paired return with the affine formula for its smaller base. -/
theorem shortcut_gapTwo_minusTen_exit_with_formula {z : ℕ} (hz : z % 3 = 2)
    (hdeep : 128 ∣ z + 10) :
    shortcutStep^[8] z = shortcutStep^[8] (9 * z + 2) ∨
      ∃ w < z, w % 3 = 2 ∧ 81 ∣ w + 1 ∧ 256 * (w + 1) = 27 * (z + 10) ∧
        shortcutStep^[8] z = 9 * w + 2 ∧ shortcutStep^[8] (9 * z + 2) = w := by
  have hmod := Nat.mod_eq_zero_of_dvd hdeep
  let k := z / 256
  have hk : z = 118 + 256 * k ∨ z = 246 + 256 * k := by dsimp [k]; omega
  rcases hk with hk | hk
  · left
    rw [hk, show 118 + 256 * k = 118 + 2 ^ 8 * k by ring,
      show 9 * (118 + 2 ^ 8 * k) + 2 = 1064 + 2 ^ 8 * (9 * k) by ring,
      shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[8] 118 = 38 by decide, show shortcutStep^[8] 1064 = 38 by decide,
      show shortcutSlope 8 118 = 81 by decide, show shortcutSlope 8 1064 = 9 by decide]
    ring
  · right
    have hk3 : k % 3 = 2 := by omega
    have he := shortcut_gapTwo_minusTen_afterEight (by omega : 0 < k + 1)
    rw [show 256 * (k + 1) - 10 = z by omega,
      show 27 * (k + 1) - 1 = 26 + 27 * k by omega] at he
    exact ⟨26 + 27 * k, by omega, by omega, ⟨(k + 1) / 3, by omega⟩, by omega, he.1, he.2⟩

/-- The two arms either merge or enter the swapped arms of a smaller
admissible comparison in the ternary center modulo 81. -/
theorem shortcut_gapTwo_minusTen_exit {z : ℕ} (hz : z % 3 = 2)
    (hdeep : 128 ∣ z + 10) :
    shortcutStep^[8] z = shortcutStep^[8] (9 * z + 2) ∨
      ∃ w < z, w % 3 = 2 ∧ 81 ∣ w + 1 ∧
        shortcutStep^[8] z = 9 * w + 2 ∧ shortcutStep^[8] (9 * z + 2) = w := by
  rcases shortcut_gapTwo_minusTen_exit_with_formula hz hdeep with h | ⟨w, hw, hm, hd, _, h₁, h₂⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, hw, hm, hd, h₁, h₂⟩

/-- The deep minus-ten comparison follows from agreement at smaller bases
for any label preserved by a shortcut. -/
theorem shortcutInvariant_gapTwo_minusTen_of_smaller {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {z : ℕ} (hz : z % 3 = 2)
    (hdeep : 128 ∣ z + 10)
    (hsmaller : ∀ a < z, a % 3 = 2 → (P a ↔ P (9 * a + 2))) :
    P z ↔ P (9 * z + 2) := by
  have hiterate (a j : ℕ) : P a ↔ P (shortcutStep^[j] a) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  rcases shortcut_gapTwo_minusTen_exit hz hdeep with hmerge | ⟨w, hw, hw3, _, hleft, hright⟩
  · exact (hmerge ▸ hiterate z 8).trans (hiterate (9 * z + 2) 8).symm
  · calc
      P z ↔ P (9 * w + 2) := hleft ▸ hiterate z 8
      _ ↔ P w := (hsmaller w hw hw3).symm
      _ ↔ P (9 * z + 2) := (hright ▸ hiterate (9 * z + 2) 8).symm

#print axioms shortcut_gapTwo_minusTen_exit_with_formula
#print axioms shortcut_gapTwo_minusTen_exit
#print axioms shortcutInvariant_gapTwo_minusTen_of_smaller

end CollatzConjecture
