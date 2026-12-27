import Mathlib
import Collatz.Community.Ledger.OrbitMinRecord

/-!
# Orbit floor bound and the cycle-minimum inequality `2^p · a^J ≤ (3a+1)^J`

`T = shortcutStep`, `J = oddCount t x`. If every orbit point `T^s x` with `s < t` is `≥ a`, then
`2^t · T^t x · a^J ≤ x · (3a+1)^J` (each odd step multiplies by at most `(3a+1)/(2a)`).
For a cycle `T^p a = a` whose minimum is `a > 0`: `2^p · a^J ≤ (3a+1)^J`, i.e.
`a ≤ 1/(2^(p/J) - 3)`: the minimum of a cycle is controlled by how close `2^p` is to `3^J`.
-/

namespace CollatzConjecture.CycleMinFloor

open Function CollatzConjecture.SignedPrefixGate

theorem floor_bound (a : ℕ) : ∀ (t x : ℕ), (∀ s, s < t → a ≤ shortcutStep^[s] x) →
    2 ^ t * shortcutStep^[t] x * a ^ (oddCount t x) ≤ x * (3 * a + 1) ^ (oddCount t x)
  | 0, x, _ => by simp [oddCount]
  | t + 1, x, hs => by
    have ih := floor_bound a t (shortcutStep x) (fun s hst => by
      have := hs (s + 1) (by omega)
      rwa [iterate_succ_apply] at this)
    have hax : a ≤ x := by simpa using hs 0 (by omega)
    rw [iterate_succ_apply, CylinderBlockMoments.oc_succ, pow_succ 2 t, pow_add, pow_add]
    generalize shortcutStep^[t] (shortcutStep x) = Z at ih ⊢
    generalize a ^ (oddCount t (shortcutStep x)) = P at ih ⊢
    generalize (3 * a + 1) ^ (oddCount t (shortcutStep x)) = Q at ih ⊢
    generalize 2 ^ t = A at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [TenHalvingMerger.step_of_even h] at ih
      rw [h, pow_zero, pow_zero, mul_one, mul_one]
      have hx : x = 2 * (x / 2) := by omega
      rw [hx]
      generalize x / 2 = y at ih ⊢
      nlinarith
    · rw [TenHalvingMerger.step_of_odd h] at ih
      have e : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      rw [h, pow_one, pow_one]
      generalize (3 * x + 1) / 2 = y at ih e
      have h1 : A * Z * P * (2 * a) ≤ y * Q * (2 * a) := Nat.mul_le_mul_right _ ih
      have h2 : a * (3 * x + 1) * Q ≤ x * (3 * a + 1) * Q :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have h3 : y * Q * (2 * a) = a * (3 * x + 1) * Q := by rw [← e]; ring
      calc A * 2 * Z * (P * a) = A * Z * P * (2 * a) := by ring
        _ ≤ y * Q * (2 * a) := h1
        _ = a * (3 * x + 1) * Q := h3
        _ ≤ x * (3 * a + 1) * Q := h2
        _ = x * (Q * (3 * a + 1)) := by ring

/-- **Cycle minimum inequality.** -/
theorem cycle_min {a p : ℕ} (ha : 0 < a) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) :
    2 ^ p * a ^ (oddCount p a) ≤ (3 * a + 1) ^ (oddCount p a) := by
  have B := floor_bound a p a (fun s _ => hmin s)
  rw [hc] at B
  have : a * (2 ^ p * a ^ (oddCount p a)) ≤ a * (3 * a + 1) ^ (oddCount p a) :=
    calc a * (2 ^ p * a ^ (oddCount p a)) = 2 ^ p * a * a ^ (oddCount p a) := by ring
      _ ≤ a * (3 * a + 1) ^ (oddCount p a) := B
  exact Nat.le_of_mul_le_mul_left this ha

/-- Least-escaper form: the whole forward orbit obeys the floor bound with `a` itself. -/
theorem least_floor {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a : ℕ}
    (ha : 0 < a) (hna : ¬ P a) (hmin : ∀ y, 0 < y → y < a → P y) (t : ℕ) :
    2 ^ t * shortcutStep^[t] a * a ^ (oddCount t a) ≤ a * (3 * a + 1) ^ (oddCount t a) :=
  floor_bound a t a (fun s _ => LeastEscaperRecord.least_ge inv ha hna hmin s)

end CollatzConjecture.CycleMinFloor
