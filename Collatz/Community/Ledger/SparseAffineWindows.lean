import Collatz.Community.Ledger.TriplingOneFamilySparseRequests
import Collatz.Community.Ledger.ShortcutBasics

/- Affine-window live ray criterion (lean-c47d412b5568).
   Exact parametric description of live source cylinders
   for StepOnS, supporting the reduction to
   noDivergentOrbit. Collatz is not proved. -/

namespace CollatzConjecture.SparseAffineWindows

open TriplingOneFamilySparseRequests (drops)

theorem drops_false_iff (n : ℕ) : ∀ (H : ℕ) (y : ℕ),
    drops n H y = false ↔
      ∀ i ≤ H, ¬ (0 < shortcutStep^[i] y ∧ shortcutStep^[i] y < n)
  | 0, y => by
      simp [drops]
  | H + 1, y => by
      have ih := drops_false_iff n H (shortcutStep y)
      simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not] at *
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi'
        · simpa using h0
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          have := (ih.mp hrest) j (by omega)
          rw [Function.iterate_succ_apply]
          exact this
      · intro h
        constructor
        · simpa using h 0 (Nat.zero_le _)
        · rw [ih]
          intro j hj
          have := h (j + 1) (by omega)
          rw [Function.iterate_succ_apply] at this
          exact this

theorem live_window {a d H u v : ℕ} (ha : 0 < a) :
    drops (a + d * u + 2 ^ H * d * v) H (a + d * u + 2 ^ H * d * v) = false ↔
      ∀ i ≤ H, a + d * u + 2 ^ H * d * v ≤
        shortcutStep^[i] (a + d * u) +
          3 ^ shortcutOddCount i (a + d * u) * (2 ^ (H - i) * d * v) := by
  set x := a + d * u with hx
  set y := x + 2 ^ H * d * v with hy
  have hypos : 0 < y := by positivity
  rw [drops_false_iff]
  constructor
  · intro h i hi
    have hnot := h i hi
    have hpos : 0 < shortcutStep^[i] y := by
      have hall : ∀ k, 0 < shortcutStep^[k] y := by
        intro k
        induction k with
        | zero => simpa using hypos
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact shortcutStep_pos ih
      exact hall i
    have hge : y ≤ shortcutStep^[i] y := by
      by_contra hlt
      exact hnot ⟨hpos, by omega⟩
    have hshift : shortcutStep^[i] y =
        shortcutStep^[i] x + 3 ^ shortcutOddCount i x * (2 ^ (H - i) * d * v) := by
      have heq : y = x + 2 ^ i * (2 ^ (H - i) * d * v) := by
        rw [hy]
        have hpow : 2 ^ i * (2 ^ (H - i) * d * v) = 2 ^ H * d * v := by
          rw [show 2 ^ i * (2 ^ (H - i) * d * v) =
              (2 ^ i * 2 ^ (H - i)) * d * v by ring,
            ← pow_add, Nat.add_sub_cancel' hi]
        rw [hpow]
      rw [heq, shortcutIterate_add_two_pow_mul]
    omega
  · intro h i hi
    have hle := h i hi
    have hshift : shortcutStep^[i] y =
        shortcutStep^[i] x + 3 ^ shortcutOddCount i x * (2 ^ (H - i) * d * v) := by
      have heq : y = x + 2 ^ i * (2 ^ (H - i) * d * v) := by
        rw [hy]
        have hpow : 2 ^ i * (2 ^ (H - i) * d * v) = 2 ^ H * d * v := by
          rw [show 2 ^ i * (2 ^ (H - i) * d * v) =
              (2 ^ i * 2 ^ (H - i)) * d * v by ring,
            ← pow_add, Nat.add_sub_cancel' hi]
        rw [hpow]
      rw [heq, shortcutIterate_add_two_pow_mul]
    intro hlt
    omega

end CollatzConjecture.SparseAffineWindows
