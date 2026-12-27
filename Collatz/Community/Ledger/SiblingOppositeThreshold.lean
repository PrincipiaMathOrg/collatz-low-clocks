import Mathlib.Tactic

/-!
# Sibling opposite-sign thresholds a <= 18 / a <= 25

Abstract conditional core: under gap hypotheses Hpos/Hneg (explicit),
the opposite-sign sibling cases with `a <= 18` (E side) and `a <= 25`
(D side) are impossible, with no size-bound instantiation.
No Step/S claim; consumer lean-d8a3cec359cd assembly.
-/

namespace SiblingOppositeThreshold

/-- E side: `E = 2^t - 3^a > 0`, `-w > wminus`, `E * (-w) < 2^d`,
`a = h + 2 + d`, `a <= 18`, Hpos gap hypothesis. -/
theorem e_side_impossible (P a d t h : ℕ) (w : ℤ)
    (hP : 8 ≤ P) (ha : a = h + 2 + d) (ha18 : a ≤ 18)
    (hE : (0 : ℤ) < 2 ^ t - 3 ^ a)
    (hw : (5 * 2 ^ (P - 2) + 55) / 17 < -w)
    (hprod : (2 ^ t - 3 ^ a) * (-w) < 2 ^ d)
    (Hpos : ∀ a t : ℕ, a ∉ ({3, 5} : Finset ℕ) → (3 : ℤ) ^ a < 2 ^ t →
      (416 : ℤ) * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a) : False := by
  have hwminus : (22 : ℤ) ≤ (5 * 2 ^ (P - 2) + 55) / 17 := by
    have h1 : (64 : ℤ) ≤ 2 ^ (P - 2) := by
      have : 2 ^ 6 ≤ 2 ^ (P - 2) := by
        apply Nat.pow_le_pow_right (by norm_num); omega
      exact_mod_cast this
    rw [Int.le_ediv_iff_mul_le (by norm_num)]
    nlinarith
  have hw23 : (23 : ℤ) ≤ -w := by omega
  by_cases hexc : a = 3 ∨ a = 5
  · have hd : d ≤ 3 := by omega
    have h2d : (2 : ℤ) ^ d ≤ 8 := by
      calc (2 : ℤ) ^ d ≤ 2 ^ 3 := by
            apply pow_le_pow_right₀ (by norm_num) hd
        _ = 8 := by norm_num
    nlinarith [hprod, hE, hw23]
  · have hgap := Hpos a t (by simp [hexc]) (by linarith)
    have hd2 : d + 2 ≤ a := by omega
    have h23E : (23 : ℤ) * (2 ^ t - 3 ^ a) < 2 ^ (a - 2) := by
      have h1 : 23 * (2 ^ t - 3 ^ a) ≤ (-w) * (2 ^ t - 3 ^ a) := by
        apply mul_le_mul_of_nonneg_right hw23 (le_of_lt hE)
      have h2 : (2 : ℤ) ^ d ≤ 2 ^ (a - 2) := by
        apply pow_le_pow_right₀ (by norm_num); omega
      have h3 : (2 ^ t - 3 ^ a) * (-w) = (-w) * (2 ^ t - 3 ^ a) := by ring
      exact h1.trans_lt ((h3 ▸ hprod).trans_le h2)
    have key : 38272 * (3 : ℤ) ^ a < 171 * 4 ^ a := by
      have ha2 : (2 : ℤ) ^ a = 4 * 2 ^ (a - 2) := by
        conv_lhs => rw [show a = (a - 2) + 2 by omega]
        rw [pow_add]; norm_num; ring
      have h4 : (4 : ℤ) ^ a = 2 ^ a * 2 ^ a := by
        rw [← mul_pow]; norm_num
      have step1 : (92 : ℤ) * (171 * (2 ^ t - 3 ^ a) * 2 ^ a) < 171 * 4 ^ a := by
        calc (92 : ℤ) * (171 * (2 ^ t - 3 ^ a) * 2 ^ a)
            = (171 * 4 * 2 ^ a) * (23 * (2 ^ t - 3 ^ a)) := by ring
          _ < (171 * 4 * 2 ^ a) * 2 ^ (a - 2) :=
            mul_lt_mul_of_pos_left h23E (by positivity)
          _ = 171 * 2 ^ a * (4 * 2 ^ (a - 2)) := by ring
          _ = 171 * 4 ^ a := by rw [← ha2, h4]; ring
      calc 38272 * (3 : ℤ) ^ a = (92 : ℤ) * ((416 : ℤ) * 3 ^ a) := by ring
        _ < (92 : ℤ) * (171 * (2 ^ t - 3 ^ a) * 2 ^ a) :=
          mul_lt_mul_of_pos_left hgap (by norm_num : (0 : ℤ) < _)
        _ < 171 * 4 ^ a := step1
    have hmono : 171 * (4 : ℤ) ^ a * 3 ^ (18 - a) ≤ 171 * 4 ^ 18 := by
      have h1 : (3 : ℤ) ^ (18 - a) ≤ 4 ^ (18 - a) := by
        apply pow_le_pow_left₀ (by norm_num) (by norm_num)
      have h2 : (4 : ℤ) ^ a * 4 ^ (18 - a) = 4 ^ 18 := by
        rw [← pow_add]; congr 1; omega
      nlinarith [h1, h2, pow_pos (show (0:ℤ) < 4 by norm_num) a]
    have hmul : 38272 * (3 : ℤ) ^ 18 < 171 * 4 ^ a * 3 ^ (18 - a) := by
      have h1 : (3 : ℤ) ^ 18 = 3 ^ a * 3 ^ (18 - a) := by
        rw [← pow_add]; congr 1; omega
      nlinarith [key, h1, pow_pos (show (0:ℤ) < 3 by norm_num) (18 - a)]
    norm_num at hmono hmul
    linarith

/-- D side: `D = 3^a - 2^t > 0`, `w > wplus`, `w * D < 2^d`,
`a = h + 2 + d`, `a <= 25`, Hneg gap hypothesis. -/
theorem d_side_impossible (P a d t h : ℕ) (w : ℤ)
    (hP : 8 ≤ P) (ha : a = h + 2 + d) (ha25 : a ≤ 25)
    (hD : (0 : ℤ) < 3 ^ a - 2 ^ t)
    (hw : (19 * 2 ^ (P - 3) + 229) / 13 < w)
    (hprod : w * (3 ^ a - 2 ^ t) < 2 ^ d)
    (Hneg : ∀ a t : ℕ, a ∉ ({2, 3, 4} : Finset ℕ) → (2 : ℤ) ^ t < 3 ^ a →
      (272 : ℤ) * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a) : False := by
  have hwplus : (64 : ℤ) ≤ (19 * 2 ^ (P - 3) + 229) / 13 := by
    have h1 : (32 : ℤ) ≤ 2 ^ (P - 3) := by
      have : 2 ^ 5 ≤ 2 ^ (P - 3) := by
        apply Nat.pow_le_pow_right (by norm_num); omega
      exact_mod_cast this
    rw [Int.le_ediv_iff_mul_le (by norm_num)]
    nlinarith
  have hw65 : (65 : ℤ) ≤ w := by omega
  by_cases hexc : a = 2 ∨ a = 3 ∨ a = 4
  · have hd : d ≤ 2 := by omega
    have h2d : (2 : ℤ) ^ d ≤ 4 := by
      calc (2 : ℤ) ^ d ≤ 2 ^ 2 := by
            apply pow_le_pow_right₀ (by norm_num) hd
        _ = 4 := by norm_num
    nlinarith [hprod, hD, hw65]
  · have hgap := Hneg a t (by simp [hexc]) (by linarith)
    have h65D : (65 : ℤ) * (3 ^ a - 2 ^ t) < 2 ^ (a - 2) := by
      have h1 : 65 * (3 ^ a - 2 ^ t) ≤ w * (3 ^ a - 2 ^ t) := by
        apply mul_le_mul_of_nonneg_right hw65 (le_of_lt hD)
      have h2 : (2 : ℤ) ^ d ≤ 2 ^ (a - 2) := by
        apply pow_le_pow_right₀ (by norm_num); omega
      exact h1.trans_lt (hprod.trans_le h2)
    have key : 70720 * (3 : ℤ) ^ a < 45 * 4 ^ a := by
      have ha2 : (2 : ℤ) ^ a = 4 * 2 ^ (a - 2) := by
        conv_lhs => rw [show a = (a - 2) + 2 by omega]
        rw [pow_add]; norm_num; ring
      have h4 : (4 : ℤ) ^ a = 2 ^ a * 2 ^ a := by
        rw [← mul_pow]; norm_num
      have step1 : (260 : ℤ) * (45 * (3 ^ a - 2 ^ t) * 2 ^ a) < 45 * 4 ^ a := by
        calc (260 : ℤ) * (45 * (3 ^ a - 2 ^ t) * 2 ^ a)
            = (45 * 4 * 2 ^ a) * (65 * (3 ^ a - 2 ^ t)) := by ring
          _ < (45 * 4 * 2 ^ a) * 2 ^ (a - 2) :=
            mul_lt_mul_of_pos_left h65D (by positivity)
          _ = 45 * 2 ^ a * (4 * 2 ^ (a - 2)) := by ring
          _ = 45 * 4 ^ a := by rw [← ha2, h4]; ring
      calc 70720 * (3 : ℤ) ^ a = (260 : ℤ) * ((272 : ℤ) * 3 ^ a) := by ring
        _ < (260 : ℤ) * (45 * (3 ^ a - 2 ^ t) * 2 ^ a) :=
          mul_lt_mul_of_pos_left hgap (by norm_num : (0 : ℤ) < _)
        _ < 45 * 4 ^ a := step1
    have hmono : 45 * (4 : ℤ) ^ a * 3 ^ (25 - a) ≤ 45 * 4 ^ 25 := by
      have h1 : (3 : ℤ) ^ (25 - a) ≤ 4 ^ (25 - a) := by
        apply pow_le_pow_left₀ (by norm_num) (by norm_num)
      have h2 : (4 : ℤ) ^ a * 4 ^ (25 - a) = 4 ^ 25 := by
        rw [← pow_add]; congr 1; omega
      nlinarith [h1, h2, pow_pos (show (0:ℤ) < 4 by norm_num) a]
    have hmul : 70720 * (3 : ℤ) ^ 25 < 45 * 4 ^ a * 3 ^ (25 - a) := by
      have h1 : (3 : ℤ) ^ 25 = 3 ^ a * 3 ^ (25 - a) := by
        rw [← pow_add]; congr 1; omega
      nlinarith [key, h1, pow_pos (show (0:ℤ) < 3 by norm_num) (25 - a)]
    norm_num at hmono hmul
    linarith

end SiblingOppositeThreshold
