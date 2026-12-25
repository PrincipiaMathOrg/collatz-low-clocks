import Mathlib
import Collatz.Community.Ledger.CycleTight

/-!
# Cycle gap `2^p (3a - J) ≤ 3^J · 3a`, and no cycle with `J ≤ 100` odd steps and minimum `≥ 3580`

`T = shortcutStep`. Bernoulli-type bound `(m+1)^J (m - J) ≤ m^(J+1)` with `m = 3a` and
`CycleMinFloor.cycle_min` give, for a cycle `T^p a = a` with minimum `a > 0` and `J = oddCount p a`:
`2^p · (3a - J) ≤ 3^J · 3a`, i.e. `2^p / 3^J ≤ 3a / (3a - J)`.
With the exact check `10094 · 3^J ≤ 10000 · 2^p` whenever `3^J < 2^p`, `J ≤ 100`
(the closest approach is `J = 94`, ratio `1.00941…`), no cycle has `J ≤ 100` and minimum `≥ 3580`.
-/

namespace CollatzConjecture.CycleSmallOdd

open Function CollatzConjecture.SignedPrefixGate

theorem bern (m : ℕ) : ∀ J, J ≤ m → (m + 1) ^ J * (m - J) ≤ m ^ (J + 1)
  | 0, _ => by simp
  | J + 1, h => by
    have ih := bern m J (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, m = J + 1 + d := ⟨m - (J + 1), by omega⟩
    have e1 : J + 1 + d - J = d + 1 := by omega
    have e2 : J + 1 + d - (J + 1) = d := by omega
    rw [e1] at ih
    rw [e2]
    generalize hX : (J + 1 + d + 1) ^ J = X at ih
    generalize hY : (J + 1 + d) ^ (J + 1) = Y at ih
    have hm : (J + 1 + d + 1) ^ (J + 1) = X * (J + 1 + d + 1) := by rw [← hX, pow_succ]
    have hm2 : (J + 1 + d) ^ (J + 1 + 1) = Y * (J + 1 + d) := by rw [← hY, pow_succ]
    rw [hm, hm2]
    have h1 : X * (d + 1) * (J + 1 + d) ≤ Y * (J + 1 + d) := Nat.mul_le_mul_right _ ih
    have h2 : X * (J + 1 + d + 1) * d ≤ X * (d + 1) * (J + 1 + d) := by
      have : (J + 1 + d + 1) * d ≤ (d + 1) * (J + 1 + d) := by nlinarith
      calc X * (J + 1 + d + 1) * d = X * ((J + 1 + d + 1) * d) := by ring
        _ ≤ X * ((d + 1) * (J + 1 + d)) := Nat.mul_le_mul_left _ this
        _ = X * (d + 1) * (J + 1 + d) := by ring
    exact h2.trans h1

theorem cycle_gap {a p : ℕ} (ha : 0 < a) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) :
    2 ^ p * (3 * a - oddCount p a) ≤ 3 ^ (oddCount p a) * (3 * a) := by
  have C := CycleMinFloor.cycle_min ha hc hmin
  generalize oddCount p a = J at C ⊢
  rcases le_or_gt J (3 * a) with hJ | hJ
  · have B := bern (3 * a) J hJ
    have : 2 ^ p * (3 * a - J) * a ^ J ≤ 3 ^ J * (3 * a) * a ^ J :=
      calc 2 ^ p * (3 * a - J) * a ^ J = (2 ^ p * a ^ J) * (3 * a - J) := by ring
        _ ≤ (3 * a + 1) ^ J * (3 * a - J) := Nat.mul_le_mul_right _ C
        _ ≤ (3 * a) ^ (J + 1) := B
        _ = 3 ^ J * (3 * a) * a ^ J := by rw [pow_succ, mul_pow]; ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  · have : 3 * a - J = 0 := by omega
    rw [this, mul_zero]
    exact Nat.zero_le _

theorem check : ∀ J < 101, ∀ p < 2 * J + 2, 3 ^ J < 2 ^ p → 10094 * 3 ^ J ≤ 10000 * 2 ^ p := by
  decide +kernel

theorem no_small_cycle {a p : ℕ} (ha : 3580 ≤ a) (hp : 0 < p) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) (hJ : oddCount p a ≤ 100) : False := by
  have ha0 : 0 < a := by omega
  have T := CycleTight.cycle_tight ha0 hp hc hmin (by omega)
  have G := cycle_gap ha0 hc hmin
  generalize oddCount p a = J at T G hJ
  have hp2 : p < 2 * J + 2 := by
    have : 2 ^ p < 2 ^ (2 * J + 2) :=
      calc 2 ^ p < 3 ^ (J + 1) := T.2
        _ < 4 ^ (J + 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
        _ = 2 ^ (2 * J + 2) := by rw [show 2 * J + 2 = 2 * (J + 1) by ring, pow_mul]; norm_num
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  have K := check J (by omega) p hp2 T.1
  have hG : 0 < 3 ^ J := by positivity
  generalize 3 ^ J = Gp at K G hG
  generalize 2 ^ p = P at K G
  have h1 : Gp * (10094 * (3 * a - J)) ≤ Gp * (10000 * (3 * a)) :=
    calc Gp * (10094 * (3 * a - J)) = (10094 * Gp) * (3 * a - J) := by ring
      _ ≤ (10000 * P) * (3 * a - J) := Nat.mul_le_mul_right _ K
      _ = 10000 * (P * (3 * a - J)) := by ring
      _ ≤ 10000 * (Gp * (3 * a)) := Nat.mul_le_mul_left _ G
      _ = Gp * (10000 * (3 * a)) := by ring
  have h2 := Nat.le_of_mul_le_mul_left h1 hG
  omega

end CollatzConjecture.CycleSmallOdd
