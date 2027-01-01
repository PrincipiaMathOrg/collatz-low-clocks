import Mathlib

/-!
Q(B) generalized excursion bound (lean-e6c1e20a775f).

Abstract rational recurrence only: identification with actual Q(B)
excursions, the census, flip sign conclusions, and both Row314
callbacks remain explicit unproved links.
-/

namespace QBExcursionBound

theorem excursion_bound {B : ℕ → ℚ} {D : ℕ → ℤ} {q : ℕ → ℕ}
    {a t : ℕ} {Dmax : ℤ}
    (hat : a ≤ t)
    (hBa : B a ≤ 0)
    (hDmax : 2 ≤ Dmax)
    (hq : ∀ j, a ≤ j → j < t → q j ≤ 1)
    (hrec : ∀ j, a ≤ j → j < t →
      B (j + 1) = ((3 : ℚ) ^ (q j) * B j + (1 - (3 : ℚ) ^ (2 - D (j + 1)))) / 2)
    (hD : ∀ j, a < j → j ≤ t → D j ≤ Dmax) :
    B t ≤ ((3 / 2 : ℚ) ^ (t - a) - 1) * (1 - (3 : ℚ) ^ (2 - Dmax)) := by
  set C : ℚ := 1 - (3 : ℚ) ^ (2 - Dmax) with hCdef
  have hC : 0 ≤ C := by
    rw [hCdef]
    have hpow : (3 : ℚ) ^ (2 - Dmax) ≤ 1 := by
      have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3)
        (show 2 - Dmax ≤ (0 : ℤ) by omega)
      simpa using h
    linarith
  have hc : ∀ j, a < j → j ≤ t → 1 - (3 : ℚ) ^ (2 - D j) ≤ C := by
    intro j haj hjt
    have hle : (3 : ℚ) ^ (2 - Dmax) ≤ (3 : ℚ) ^ (2 - D j) :=
      zpow_le_zpow_right₀ (by norm_num) (by have := hD j haj hjt; omega)
    rw [hCdef]
    linarith
  have key : ∀ n, a + n ≤ t → B (a + n) ≤ ((3 / 2 : ℚ) ^ n - 1) * C := by
    intro n
    induction n with
    | zero =>
        intro _
        simpa using hBa
    | succ n ih =>
        intro hn
        have hn' : a + n ≤ t := by omega
        have ih' := ih hn'
        have hjt : a + n < t := by omega
        have hrec' := hrec (a + n) (by omega) hjt
        have hc' : 1 - (3 : ℚ) ^ (2 - D (a + n + 1)) ≤ C :=
          hc (a + n + 1) (by omega) (by omega)
        have hq' : q (a + n) ≤ 1 := hq (a + n) (by omega) hjt
        have hpow32 : (1 : ℚ) ≤ (3 / 2) ^ n := one_le_pow₀ (by norm_num)
        have hsucc : (3 / 2 : ℚ) ^ (n + 1) = (3 / 2) * (3 / 2) ^ n := by
          rw [pow_succ]
          ring
        have hgoal_eq : a + (n + 1) = a + n + 1 := by ring
        rw [hgoal_eq, hrec', hsucc]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq' with h0 | h1
        · rw [h0]
          simp only [pow_zero, one_mul]
          have hnonneg : 0 ≤ ((3 / 2 : ℚ) ^ n - 1) * C :=
            mul_nonneg (by linarith) hC
          linarith
        · rw [h1]
          norm_num
          linarith
  have h := key (t - a) (by omega)
  rwa [Nat.add_sub_cancel' hat] at h

theorem excursion_nonpos_of_Dmax_le_two {B : ℕ → ℚ} {D : ℕ → ℤ} {q : ℕ → ℕ}
    {a t : ℕ} {Dmax : ℤ}
    (hat : a ≤ t)
    (hBa : B a ≤ 0)
    (hDmax : 2 ≤ Dmax)
    (hDmax2 : Dmax ≤ 2)
    (hq : ∀ j, a ≤ j → j < t → q j ≤ 1)
    (hrec : ∀ j, a ≤ j → j < t →
      B (j + 1) = ((3 : ℚ) ^ (q j) * B j + (1 - (3 : ℚ) ^ (2 - D (j + 1)))) / 2)
    (hD : ∀ j, a < j → j ≤ t → D j ≤ Dmax) :
    B t ≤ 0 := by
  have h := excursion_bound hat hBa hDmax hq hrec hD
  have hDmax_eq : Dmax = 2 := by omega
  rw [hDmax_eq] at h
  simpa using h

#print axioms excursion_bound
#print axioms excursion_nonpos_of_Dmax_le_two

end QBExcursionBound
