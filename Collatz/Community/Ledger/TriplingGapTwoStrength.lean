import Collatz.Community.Ledger.TriplingGradeThreeCrestStrength

/-! # Strength of the full gap-two tower family

For an invariant label and each G >= 1, the comparison of grades G and G+2
on EVERY positive odd cofactor is exactly the normalized negative floor at G.
At G=3 its two-way form is equivalent to constancy on positive arguments.
Odd cofactors divisible by three are included; the normalized unit u may be even.
No comparison is paid here, and no conclusion for a restricted cofactor ray,
a single implication at G=3, or general G>=4 constancy is asserted.

This root-authored bridge connects Anton's common (K) shape to the previously
accepted fixed-grade calibration and grade-three descent. It supports the
held Three/common-tower strength task; it does not close that callback.
-/
namespace CollatzConjecture.TriplingGapTwoStrength
open private easy_half strip_power from Collatz.Community.Ledger.TriplingFixedNegativeJumpGrid
open private constancy_of_core from Collatz.Community.Ledger.TriplingGradeThreeCrestStrength

private theorem gap_two_iff_negative_floor {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (G : ℕ) (hG : 1 ≤ G) :
    (∀ w : ℕ, 0 < w → Odd w →
      (P (3 ^ G * w - 1) ↔ P (3 ^ (G + 2) * w - 1))) ↔
    (∀ s u : ℕ, 0 < u → ¬ 3 ∣ u →
      (P (3 ^ (G + s) * u - 1) ↔ P u)) := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n = 0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  constructor
  · intro gap
    apply (TriplingFixedNegativeJumpGrid.deep_jump_iff_negative_floor hp G hG).mp
    intro w positive odd hard
    have next : (3 * (3 ^ G * w)) % 4 = 3 := by
      rw [Nat.mul_mod, hard]
    have free := easy_half inv (3 * (3 ^ G * w)) next
    have one : 3 * (3 ^ G * w) = 3 ^ (G + 1) * w := by
      rw [pow_succ]
      ring
    have two : 3 * (3 * (3 ^ G * w)) = 3 ^ (G + 2) * w := by
      rw [show G + 2 = (G + 1) + 1 by omega, pow_succ, pow_succ]
      ring
    rw [two, one] at free
    exact (gap w positive odd).trans free.symm
  · intro floor w positive _
    obtain ⟨d, u, up, unit, shape⟩ := strip_power 3 w (by decide) positive
    have lo := floor d u up unit
    have hi := floor (d + 2) u up unit
    have lower : 3 ^ G * w = 3 ^ (G + d) * u := by
      rw [shape, pow_add]
      ring
    have upper : 3 ^ (G + 2) * w = 3 ^ (G + (d + 2)) * u := by
      rw [shape, show G + (d + 2) = (G + 2) + d by omega, pow_add]
      ring
    rw [lower, upper]
    exact lo.trans hi.symm

private theorem grade_three_iff_constancy {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n))) :
    (∀ w : ℕ, 0 < w → Odd w → (P (27 * w - 1) ↔ P (243 * w - 1))) ↔
    (∀ n : ℕ, 0 < n → (P n ↔ P 1)) := by
  constructor
  · intro gap
    have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
      by_cases zero : n = 0
      · subst n
        simp [shortcutStep]
      · exact hp n (Nat.pos_of_ne_zero zero)
    have floor := (gap_two_iff_negative_floor hp 3 (by decide)).mp gap
    apply constancy_of_core inv
    intro q qp
    obtain ⟨d, b, bp, unit, shape⟩ := strip_power 3 q (by decide) qp
    have label := floor d b bp unit
    have eq : 3 ^ (3 + d) * b = 27 * q := by rw [shape, pow_add]; ring
    rw [eq] at label
    exact ⟨b, bp, Nat.le_of_dvd qp ⟨3 ^ d, by rw [shape]; ring⟩, label⟩
  · intro all w wp _
    exact (all (27 * w - 1) (by omega)).trans (all (243 * w - 1) (by omega)).symm


theorem gap_two_strength {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n))) :
    (∀ G : ℕ, 1 ≤ G →
      ((∀ w : ℕ, 0 < w → Odd w →
        (P (3 ^ G * w - 1) ↔ P (3 ^ (G + 2) * w - 1))) ↔
       (∀ s u : ℕ, 0 < u → ¬ 3 ∣ u →
        (P (3 ^ (G + s) * u - 1) ↔ P u)))) ∧
    ((∀ w : ℕ, 0 < w → Odd w → (P (27 * w - 1) ↔ P (243 * w - 1))) ↔
     (∀ n : ℕ, 0 < n → (P n ↔ P 1))) :=
  ⟨fun G hG => gap_two_iff_negative_floor hp G hG, grade_three_iff_constancy hp⟩

#print axioms gap_two_strength
end CollatzConjecture.TriplingGapTwoStrength
