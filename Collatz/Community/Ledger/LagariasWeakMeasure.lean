import Mathlib.Tactic

/-!
# LagariasJoin weak measure hypothesis C = 383051

Abstract conditional core: Hpos/Hneg conclusions from the weaker
measure hypotheses with constant 383051 for `a >= 126`, joined with
finite-range gap lemmas for `a < 126` stated as explicit hypotheses
(imports of the landed finite lemmas are not assumed here).
The measure hypotheses themselves are not proved; no logs/Lagarias
in Lean, no Step/S claim.
-/

namespace LagariasWeakMeasure

/-- Ratio step: `(a+1)^14 <= 2 * a^14` for `a >= 126`. -/
theorem pow14_step (a : ℕ) (ha : 126 ≤ a) : (a + 1) ^ 14 ≤ 2 * a ^ 14 := by
  have h1 : (126 * (a + 1)) ^ 14 ≤ (127 * a) ^ 14 :=
    Nat.pow_le_pow_left (by omega) 14
  rw [mul_pow, mul_pow] at h1
  have h2 : (127 : ℕ) ^ 14 ≤ 2 * 126 ^ 14 := by norm_num
  have h3 : 126 ^ 14 * (a + 1) ^ 14 ≤ 126 ^ 14 * (2 * a ^ 14) := by
    calc 126 ^ 14 * (a + 1) ^ 14 ≤ 127 ^ 14 * a ^ 14 := h1
      _ ≤ (2 * 126 ^ 14) * a ^ 14 :=
        Nat.mul_le_mul_right _ h2
      _ = 126 ^ 14 * (2 * a ^ 14) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- Tail bound, D-strength form: `544 * 383051 * a^14 <= 45 * 2^a`
for `a >= 126`. -/
theorem tail_bound (a : ℕ) (ha : 126 ≤ a) :
    544 * 383051 * a ^ 14 ≤ 45 * 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    calc 544 * 383051 * (a + 1) ^ 14
        ≤ 544 * 383051 * (2 * a ^ 14) :=
          Nat.mul_le_mul_left _ (pow14_step a ha)
      _ = 2 * (544 * 383051 * a ^ 14) := by ring
      _ ≤ 2 * (45 * 2 ^ a) := Nat.mul_le_mul_left _ ih
      _ = 45 * 2 ^ (a + 1) := by rw [pow_succ]; ring

/-- Hpos conclusion from the weak measure hypothesis (a >= 126)
joined with the finite-range lemma (a < 126), both explicit. -/
theorem hpos_weak
    (hmeas : ∀ a t : ℕ, 126 ≤ a → (3 : ℤ) ^ a < 2 ^ t →
      (3 : ℤ) ^ a < 383051 * a ^ 14 * (2 ^ t - 3 ^ a))
    (hfin : ∀ a t : ℕ, 2 ≤ a → a < 126 → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < 2 ^ t →
      5 * (3 : ℤ) ^ a < 2 * 2 ^ a * (2 ^ t - 3 ^ a)) :
    ∀ a t : ℕ, 2 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < 2 ^ t →
      (416 : ℤ) * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a := by
  intro a t ha2 hexc hlt
  by_cases h126 : 126 ≤ a
  · have hE : (0 : ℤ) < 2 ^ t - 3 ^ a := by linarith
    have hm := hmeas a t h126 hlt
    have htail : (416 : ℤ) * 383051 * a ^ 14 ≤ 171 * 2 ^ a := by
      have h := tail_bound a h126
      have h' : (544 : ℤ) * 383051 * a ^ 14 ≤ 45 * 2 ^ a := by
        exact_mod_cast h
      have hpos : (0 : ℤ) ≤ (a : ℤ) ^ 14 := by positivity
      have h2a : (0 : ℤ) ≤ (2 : ℤ) ^ a := by positivity
      nlinarith
    calc (416 : ℤ) * 3 ^ a
        < 416 * (383051 * a ^ 14 * (2 ^ t - 3 ^ a)) :=
          mul_lt_mul_of_pos_left hm (by norm_num)
      _ = (416 * 383051 * a ^ 14) * (2 ^ t - 3 ^ a) := by ring
      _ ≤ (171 * 2 ^ a) * (2 ^ t - 3 ^ a) :=
          mul_le_mul_of_nonneg_right htail (le_of_lt hE)
      _ = 171 * (2 ^ t - 3 ^ a) * 2 ^ a := by ring
  · have hf := hfin a t ha2 (by omega) hexc hlt
    have hE : (0 : ℤ) < 2 ^ t - 3 ^ a := by linarith
    nlinarith [hf, mul_pos hE (show (0 : ℤ) < 2 ^ a by positivity)]

/-- Hneg conclusion from the weak measure hypothesis (a >= 126)
joined with the finite-range lemma (a < 126), both explicit. -/
theorem hneg_weak
    (hmeas : ∀ a t : ℕ, 126 ≤ a → (2 : ℤ) ^ t < 3 ^ a →
      (3 : ℤ) ^ a < 2 * 383051 * a ^ 14 * (3 ^ a - 2 ^ t))
    (hfin : ∀ a t : ℕ, 2 ≤ a → a < 126 → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < 3 ^ a →
      13 * (3 : ℤ) ^ a < 2 * 2 ^ a * (3 ^ a - 2 ^ t)) :
    ∀ a t : ℕ, 2 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < 3 ^ a →
      (272 : ℤ) * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a := by
  intro a t ha2 hexc hlt
  by_cases h126 : 126 ≤ a
  · have hD : (0 : ℤ) < 3 ^ a - 2 ^ t := by linarith
    have hm := hmeas a t h126 hlt
    have htail : (544 : ℤ) * 383051 * a ^ 14 ≤ 45 * 2 ^ a := by
      have h := tail_bound a h126
      exact_mod_cast h
    calc (272 : ℤ) * 3 ^ a
        < 272 * (2 * 383051 * a ^ 14 * (3 ^ a - 2 ^ t)) :=
          mul_lt_mul_of_pos_left hm (by norm_num)
      _ = (544 * 383051 * a ^ 14) * (3 ^ a - 2 ^ t) := by ring
      _ ≤ (45 * 2 ^ a) * (3 ^ a - 2 ^ t) :=
          mul_le_mul_of_nonneg_right htail (le_of_lt hD)
      _ = 45 * (3 ^ a - 2 ^ t) * 2 ^ a := by ring
  · have hf := hfin a t ha2 (by omega) hexc hlt
    have hD : (0 : ℤ) < 3 ^ a - 2 ^ t := by linarith
    nlinarith [hf, mul_pos hD (show (0 : ℤ) < 2 ^ a by positivity)]

end LagariasWeakMeasure
