import Collatz.Ledger.GapTwoQuarterCenter

/-! Even comparison bases suffice for every reference with
`3^8 ∣ 4*z+1`. The intermediate even bases may exceed `z`. -/

namespace CollatzConjecture

open Function

/-- The affine boundedness comparison restricted to even bases. -/
def EvenGapTwoComparison : Prop :=
  ∀ w : ℕ, Even w → w % 3 = 2 → (HasBoundedOrbit w ↔ HasBoundedOrbit (9 * w + 2))

private theorem gapTwoEven_edgeSixteen (heven : EvenGapTwoComparison) {k : ℕ} (hk : 0 < k) :
    HasBoundedOrbit (3 ^ 12 * k - 1) ↔ HasBoundedOrbit (3 ^ 8 * k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let w := 98288 + 98304 * j
  have hL : shortcutStep^[15] w = 3 ^ 12 * (j + 1) - 1 := by
    dsimp only [w]
    rw [show 98288 + 98304 * j = 98288 + 2 ^ 15 * (3 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[15] 98288 = 531440 by decide,
      show shortcutSlope 15 98288 = 3 ^ 11 by decide]
    omega
  have hR : shortcutStep^[15] (9 * w + 2) = 3 ^ 8 * (j + 1) - 1 := by
    dsimp only [w]
    rw [show 9 * (98288 + 98304 * j) + 2 = 884594 + 2 ^ 15 * (27 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[15] 884594 = 6560 by decide,
      show shortcutSlope 15 884594 = 3 ^ 5 by decide]
    omega
  have h₁ := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 15) (u := 0)
    (by simpa only [iterate_zero, id_eq] using hL)
  have h₂ := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 15) (u := 0)
    (by simpa only [iterate_zero, id_eq] using hR)
  exact h₁.symm.trans ((heven w (by rw [Nat.even_iff]; dsimp [w]; omega)
    (by dsimp [w]; omega)).trans h₂)

private theorem gapTwoEven_edgeFiftyEight (heven : EvenGapTwoComparison) {k : ℕ} (hk : 0 < k) :
    HasBoundedOrbit (3 ^ 22 * k - 1) ↔ HasBoundedOrbit (3 ^ 15 * k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let w := 805306310 + 805306368 * j
  have hL : shortcutStep^[28] w = 3 ^ 22 * (j + 1) - 1 := by
    dsimp only [w]
    rw [show 805306310 + 805306368 * j = 805306310 + 2 ^ 28 * (3 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[28] 805306310 = 31381059608 by decide,
      show shortcutSlope 28 805306310 = 3 ^ 21 by decide]
    omega
  have hR : shortcutStep^[28] (9 * w + 2) = 3 ^ 15 * (j + 1) - 1 := by
    dsimp only [w]
    rw [show 9 * (805306310 + 805306368 * j) + 2 =
        7247756792 + 2 ^ 28 * (27 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[28] 7247756792 = 14348906 by decide,
      show shortcutSlope 28 7247756792 = 3 ^ 12 by decide]
    omega
  have h₁ := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 28) (u := 0)
    (by simpa only [iterate_zero, id_eq] using hL)
  have h₂ := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 28) (u := 0)
    (by simpa only [iterate_zero, id_eq] using hR)
  exact h₁.symm.trans ((heven w (by rw [Nat.even_iff]; dsimp [w]; omega)
    (by dsimp [w]; omega)).trans h₂)

private theorem gapTwoEven_free_phase {x : ℕ} (hmod : x % 4 = 3) :
    HasBoundedOrbit (x - 1) ↔ HasBoundedOrbit (3 * x - 1) := by
  let q := x / 4
  have hx : x = 4 * q + 3 := by dsimp only [q]; omega
  have hL : x - 1 = 2 + 2 ^ 2 * q := by omega
  have hR : 3 * x - 1 = 8 + 2 ^ 2 * (3 * q) := by omega
  apply hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 2) (u := 2)
  rw [hL, hR, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[2] 2 = 2 by decide, show shortcutStep^[2] 8 = 2 by decide,
    show shortcutSlope 2 2 = 3 by decide, show shortcutSlope 2 8 = 1 by decide]
  ring

/-- Every comparison at ternary precision eight in `4*z+1` follows
from the even-base comparisons alone. -/
theorem gapTwo_quarterCenter_eight_of_even (heven : EvenGapTwoComparison) {z : ℕ}
    (hdiv : 3 ^ 8 ∣ 4 * z + 1) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2) := by
  obtain ⟨k, hδ⟩ := hdiv
  have hk : 0 < k := by by_contra! h; interval_cases k; simp at hδ
  have hmod : k % 4 = 1 := by
    have hn : (3 ^ 8 : ℕ) = 6561 := by decide
    rw [hn] at hδ
    omega
  let x := fun j : ℕ => 3 ^ j * k - 1
  have hFour (j : ℕ) : HasBoundedOrbit (x (j + 12)) ↔ HasBoundedOrbit (x (j + 8)) := by
    have h := gapTwoEven_edgeSixteen heven (k := 3 ^ j * k) (by positivity)
    simpa only [x, pow_add, mul_assoc, mul_left_comm (3 ^ 12), mul_left_comm (3 ^ 8)] using h
  have hFree {j : ℕ} (ho : (3 : ℕ) ^ j % 4 = 3) :
      HasBoundedOrbit (x j) ↔ HasBoundedOrbit (x (j + 1)) := by
    have hm : (3 ^ j * k) % 4 = 3 := by
      rw [Nat.mul_mod, ho, hmod]
    have h := gapTwoEven_free_phase hm
    simpa only [x, pow_succ, mul_assoc, mul_left_comm (3 : ℕ)] using h
  have hL : shortcutStep^[2] (x 8) = z := by
    have h : x 8 = 0 + 2 ^ 2 * z := by dsimp [x]; rw [← hδ]; omega
    rw [h, shortcutIterate_add_pow, show shortcutStep^[2] 0 = 0 by decide,
      show shortcutSlope 2 0 = 1 by decide]
    simp
  have hR : shortcutStep^[2] (x 9) = 9 * z + 2 := by
    have h : x 9 = 2 + 2 ^ 2 * (3 * z) := by
      dsimp [x]
      rw [show (3 : ℕ) ^ 9 * k = 3 * (3 ^ 8 * k) by ring, ← hδ]
      omega
    rw [h, shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
      show shortcutSlope 2 2 = 3 by decide]
    omega
  have hL' := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 2) (u := 0)
    (by simpa only [iterate_zero, id_eq] using hL)
  have hR' := hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 2) (u := 0)
    (by simpa only [iterate_zero, id_eq] using hR)
  calc
    HasBoundedOrbit z ↔ HasBoundedOrbit (x 8) := hL'.symm
    _ ↔ HasBoundedOrbit (x 12) := (hFour 0).symm
    _ ↔ HasBoundedOrbit (x 16) := (hFour 4).symm
    _ ↔ HasBoundedOrbit (x 15) := (hFree (j := 15) (by decide)).symm
    _ ↔ HasBoundedOrbit (x 22) := (gapTwoEven_edgeFiftyEight heven hk).symm
    _ ↔ HasBoundedOrbit (x 18) := hFour 10
    _ ↔ HasBoundedOrbit (x 14) := hFour 6
    _ ↔ HasBoundedOrbit (x 10) := hFour 2
    _ ↔ HasBoundedOrbit (x 9) := (hFree (j := 9) (by decide)).symm
    _ ↔ HasBoundedOrbit (9 * z + 2) := hR'

#print axioms gapTwo_quarterCenter_eight_of_even

end CollatzConjecture
