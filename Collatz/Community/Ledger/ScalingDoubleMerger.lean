import Mathlib

/-!
# Scaling double merger with σ < 1 is impossible (n-62ec76ae16 Theorem 2)

Notation: B(k) = 10 + 144 k, X(k) = 89 + 1296 k = 9 B(k) - 1.  In the explicit (tower) regime
the B-arm at clock b has the normal form T^[b] B(k) = y + P·u with y ∈ {1, 2}, and the X-arm at
clock b' has T^[b'] X(k) = -1 + Q·u, where u is the odd part of t(k) and P, Q depend only on
the clocks and L (n-62ec76ae16 §0, checked in n-6ce611168a).  A scaling double merger is
B(v) = 2^a T^[b] B(k), X(v) = 2^a' T^[b'] X(k) with integer (possibly negative) a, a'.
Since X(v) = 9 B(v) - 1, this gives 9·2^a (y + P u) - 1 = 2^a' (-1 + Q u).
A limiting-word family is one where this holds for two different values of u.

`no_scaling`: no such family exists, for any a, a' ∈ ℤ, any P, Q and y ∈ {1, 2}.  In particular
there is none with σ = 2^d 3^o < 1.  The core is `const_ne`: 9 y 2^a + 2^a' ≠ 1
(the two-line proof of n-6ce611168a).
-/

namespace CollatzConjecture.ScalingDoubleMerger

theorem X_eq_nine_B (v : ℤ) : (89 + 1296 * v) = 9 * (10 + 144 * v) - 1 := by ring

/-- 9·2^p + 2^q = 2^K has no solution in naturals. -/
theorem nat_core : ∀ K p q : ℕ, 9 * 2 ^ p + 2 ^ q = 2 ^ K → False := by
  intro K
  induction K with
  | zero =>
    intro p q h
    rw [pow_zero] at h
    have hp : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    generalize 2 ^ p = A at h hp
    generalize 2 ^ q = B at h
    omega
  | succ K ih =>
    intro p q h
    rw [pow_succ] at h
    cases p with
    | zero =>
      rw [pow_zero] at h
      cases q with
      | zero =>
        rw [pow_zero] at h
        cases K with
        | zero => rw [pow_zero] at h; omega
        | succ K =>
          rw [pow_succ] at h
          generalize 2 ^ K = A at h
          omega
      | succ q =>
        rw [pow_succ] at h
        generalize 2 ^ q = B at h
        generalize 2 ^ K = A at h
        omega
    | succ p =>
      cases q with
      | zero =>
        rw [pow_zero, pow_succ] at h
        generalize 2 ^ p = B at h
        generalize 2 ^ K = A at h
        omega
      | succ q =>
        rw [pow_succ, pow_succ] at h
        have h2 : (9 * 2 ^ p + 2 ^ q) * 2 = 2 ^ K * 2 := by rw [← h]; ring
        exact ih p q (Nat.eq_of_mul_eq_mul_right (by norm_num) h2)

/-- 9·2^m + 2^n ≠ 1 for all integers m, n. -/
theorem zpow_core (m n : ℤ) : (9 : ℚ) * 2 ^ m + 2 ^ n ≠ 1 := by
  intro h
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = |m| + |n| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; have := abs_nonneg m; have := abs_nonneg n; linarith
  have hmK : 0 ≤ m + K := by rw [hK]; have := neg_abs_le m; have := abs_nonneg n; linarith
  have hnK : 0 ≤ n + K := by rw [hK]; have := neg_abs_le n; have := abs_nonneg m; linarith
  have two : (2 : ℚ) ≠ 0 := two_ne_zero
  have e : (9 : ℚ) * 2 ^ (m + K) + 2 ^ (n + K) = 2 ^ K := by
    rw [zpow_add₀ two m K, zpow_add₀ two n K]
    calc (9 : ℚ) * (2 ^ m * 2 ^ K) + 2 ^ n * 2 ^ K = (9 * 2 ^ m + 2 ^ n) * 2 ^ K := by ring
      _ = 2 ^ K := by rw [h, one_mul]
  have conv : ∀ z : ℤ, 0 ≤ z → (2 : ℚ) ^ z = ((2 ^ z.toNat : ℕ) : ℚ) := by
    intro z hz
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg hz]
  rw [conv _ hmK, conv _ hnK, conv _ hK0] at e
  have e' : 9 * 2 ^ (m + K).toNat + 2 ^ (n + K).toNat = 2 ^ K.toNat := by exact_mod_cast e
  exact nat_core _ _ _ e'

/-- The constant-term obstruction: 9 y 2^a + 2^a' ≠ 1 for y ∈ {1, 2}. -/
theorem const_ne (y : ℚ) (hy : y = 1 ∨ y = 2) (a a' : ℤ) : 9 * y * (2 : ℚ) ^ a + 2 ^ a' ≠ 1 := by
  rcases hy with rfl | rfl
  · simpa using zpow_core a a'
  · have : (9 : ℚ) * 2 * 2 ^ a = 9 * 2 ^ (a + 1) := by
      rw [zpow_add_one₀ two_ne_zero]; ring
    rw [this]
    exact zpow_core (a + 1) a'

/-- n-62ec76ae16 Theorem 2: no scaling double merger.  If
9·2^a (y + P u) - 1 = 2^a' (-1 + Q u) holds for two different u, with y ∈ {1, 2}
(the B-arm and X-arm explicit-regime normal forms), then False, for all integers a, a'. -/
theorem no_scaling (y P Q : ℚ) (hy : y = 1 ∨ y = 2) (a a' : ℤ) {u₁ u₂ : ℚ} (hu : u₁ ≠ u₂)
    (h₁ : 9 * ((2 : ℚ) ^ a * (y + P * u₁)) - 1 = 2 ^ a' * (-1 + Q * u₁))
    (h₂ : 9 * ((2 : ℚ) ^ a * (y + P * u₂)) - 1 = 2 ^ a' * (-1 + Q * u₂)) : False := by
  have hm : (9 * 2 ^ a * P - 2 ^ a' * Q) * (u₁ - u₂) = 0 := by linear_combination h₁ - h₂
  rcases mul_eq_zero.mp hm with hc | hc
  · exact const_ne y hy a a' (by linear_combination h₁ - u₁ * hc)
  · exact hu (sub_eq_zero.mp hc)

/-- The same with the merger written in terms of B(v), X(v) and the two arms' values:
B(v) = 2^a·TB, X(v) = 2^a'·TX, TB = y + P u, TX = -1 + Q u, for two different u
(and possibly different v) cannot all hold. -/
theorem no_scaling_merger (y P Q : ℚ) (hy : y = 1 ∨ y = 2) (a a' : ℤ) {u₁ u₂ v₁ v₂ : ℚ}
    (hu : u₁ ≠ u₂)
    (hB₁ : 10 + 144 * v₁ = (2 : ℚ) ^ a * (y + P * u₁))
    (hX₁ : 89 + 1296 * v₁ = (2 : ℚ) ^ a' * (-1 + Q * u₁))
    (hB₂ : 10 + 144 * v₂ = (2 : ℚ) ^ a * (y + P * u₂))
    (hX₂ : 89 + 1296 * v₂ = (2 : ℚ) ^ a' * (-1 + Q * u₂)) : False :=
  no_scaling y P Q hy a a' hu (by linear_combination hX₁ - 9 * hB₁)
    (by linear_combination hX₂ - 9 * hB₂)

#print axioms no_scaling
#print axioms no_scaling_merger

end CollatzConjecture.ScalingDoubleMerger
