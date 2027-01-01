import Collatz.Community.Ledger.BoundedTriplingAll

namespace CollatzConjecture.LocalQRadius
open Function
open private evenTripling_halve evenTripling_odd evenTripling_odd_step evenTripling_iterate
  from Collatz.Ledger.EvenTriplingReduction

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem induction_below {P : ℕ → Prop} (hp : Inv P) (h₁ : P 1) (N : ℕ)
    (htrip : ∀ q : ℕ, q ≤ N → Odd q → q % 8 ≠ 7 → P q → P (3*q))
    {n : ℕ} (hn : 0 < n) (bounded : n ≤ N) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · simpa only [h] using h₁
    by_cases hne : Even n
    · let a := n / 2
      have he := Nat.even_iff.mp hne
      have ha : n = 2 * a := by dsimp only [a]; omega
      rw [ha]
      exact (evenTripling_halve hp 1 a).mpr (ih a (by omega) (by omega) (by omega))
    have hno := Nat.not_even_iff_odd.mp hne
    have hn2 := Nat.odd_iff.mp hno
    by_cases h4 : n % 4 = 1
    · let a := (3 * n + 1) / 4
      have ha : 3 * n + 1 = 4 * a := by dsimp only [a]; omega
      have h := evenTripling_odd hp hno
      rw [ha] at h
      exact h.mpr ((evenTripling_halve hp 2 a).mpr (ih a (by omega) (by omega) (by omega)))
    have hn4 : n % 4 = 3 := by omega
    by_cases hz : n % 3 = 0
    · let a := n / 3
      have ha : n = 3 * a := by dsimp only [a]; omega
      rw [ha]
      exact htrip a (by omega) (by rw [Nat.odd_iff]; omega) (by omega) (ih a (by omega) (by omega) (by omega))
    by_cases ht : n % 3 = 2
    · let a := n / 3
      have hs : 3 * (2 * a + 1) + 1 = 2 * n := by dsimp only [a]; omega
      have ho : Odd (2 * a + 1) := by rw [Nat.odd_iff]; omega
      exact (evenTripling_odd_step hp ho hs).mp (ih _ (by omega) (by omega) (by omega))
    let t := n / 18
    have hforms : n = 18 * t + 13 ∨ n = 18 * t + 7 ∨ n = 18 * t + 1 := by
      dsimp only [t]
      omega
    rcases hforms with h₁₃ | h₇ | h₁'
    · have hs : shortcutStep^[3] (16 * t + 11) = n := by
        rw [h₁₃, show 16 * t + 11 = 11 + 2 ^ 3 * (2 * t) by ring,
          shortcutIterate_add_pow, show shortcutStep^[3] 11 = 13 by decide,
          show shortcutSlope 3 11 = 9 by decide]
        ring
      exact (evenTripling_iterate hp hs).mp (ih _ (by omega) (by omega) (by omega))
    · have hsource : P (3 * (8 * t + 3)) := htrip _ (by omega) (by rw [Nat.odd_iff]; omega)
        (by omega) (ih _ (by omega) (by omega) (by omega))
      have hs : shortcutStep^[2] (3 * (8 * t + 3)) = n := by
        rw [h₇, show 3 * (8 * t + 3) = 9 + 2 ^ 2 * (6 * t) by ring,
          shortcutIterate_add_pow, show shortcutStep^[2] 9 = 7 by decide,
          show shortcutSlope 2 9 = 3 by decide]
        ring
      exact (evenTripling_iterate hp hs).mp hsource
    · have htp : 0 < t := by omega
      have hsource : P (3 * (16 * t + 1)) := htrip _ (by omega) (by rw [Nat.odd_iff]; omega)
        (by omega) (ih _ (by omega) (by omega) (by omega))
      have hs : shortcutStep^[4] (3 * (16 * t + 1)) = 27 * t + 2 := by
        rw [show 3 * (16 * t + 1) = 3 + 2 ^ 4 * (3 * t) by ring,
          shortcutIterate_add_pow, show shortcutStep^[4] 3 = 2 by decide,
          show shortcutSlope 4 3 = 9 by decide]
        ring
      have hgoal := evenTripling_odd_step hp hno (b := 27 * t + 2) (by omega)
      exact hgoal.mpr ((evenTripling_iterate hp hs).mp hsource)

/-- A finite bank of genuine residue-one Q comparisons determines the label at n. -/
theorem original {P : ℕ → Prop} (hp : Inv P) (n : ℕ) (pos : 0 < n)
    (bank : Bank P (2^78*n)) : P n ↔ P 1 := by
  apply induction_below (P := fun x => P x ↔ P 1) (N := n) ?_ Iff.rfl ?_ pos le_rfl
  · intro x
    exact ⟨fun hx => (hp x).symm.trans hx, fun hx => (hp x).trans hx⟩
  · intro q bound odd _ reach
    exact (triple hp bank odd (Nat.mul_le_mul_left _ bound)).symm.trans reach

#print axioms original
end CollatzConjecture.LocalQRadius
