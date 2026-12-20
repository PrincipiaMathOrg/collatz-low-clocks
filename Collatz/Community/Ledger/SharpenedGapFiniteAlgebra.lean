import Mathlib

namespace SharpenedGapFiniteAlgebra

/-- imin table from n-bfe2260ca5 (paper), indices 0..7. -/
def imin : ℕ → ℕ
  | 0 => 11
  | 1 => 9
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 2
  | 6 => 1
  | 7 => 0
  | _ => 0

def constN (n : ℕ) : ℚ := 1 / (2 ^ imin n * 3 ^ n)

def T : ℚ := 251 / 139968

def F (n : ℕ) : ℚ := 152 * 2 ^ imin n / 3 ^ (7 - n)

theorem const_values :
    constN 0 = 1 / 2048 ∧ constN 1 = 1 / 1536 ∧ constN 2 = 1 / 576 ∧
    constN 3 = 1 / 864 ∧ constN 4 = 1 / 1296 ∧ constN 5 = 1 / 972 ∧
    constN 6 = 1 / 1458 ∧ constN 7 = 1 / 2187 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [constN, imin]

theorem sum_2_6 : (constN 2 + constN 3 + constN 4 + constN 5 + constN 6) / 3 = T := by
  norm_num [constN, imin, T]

theorem sum_1_6 :
    (constN 1 + constN 2 + constN 3 + constN 4 + constN 5 + constN 6) / 3
      = T + 1 / 4608 := by
  norm_num [constN, imin, T]

theorem sum_0_6 :
    (constN 0 + constN 1 + constN 2 + constN 3 + constN 4 + constN 5 + constN 6) / 3
      = T + 7 / 18432 := by
  norm_num [constN, imin, T]

theorem sum_3_6 : (constN 3 + constN 4 + constN 5 + constN 6) / 3 = T - 1 / 1728 := by
  norm_num [constN, imin, T]

theorem f2_value : F 2 = 9728 / 243 := by norm_num [F, imin]

theorem t_div_const2 : T / constN 2 = F 2 - 39 := by
  norm_num [T, constN, imin, F]

theorem phi_y : (152 : ℚ) / 2187 - T = 13 / 192 := by norm_num [T]

/-- alpha_2 in [39, F_2], odd integer, forces 39. -/
theorem alpha2_odd_int {a : ℤ} (hlo : 39 ≤ a) (hhi : (a : ℚ) ≤ F 2)
    (hodd : Odd a) : a = 39 := by
  rw [f2_value] at hhi
  have h41 : a < 41 := by
    by_contra h
    push Not at h
    have : (41 : ℚ) ≤ a := by exact_mod_cast h
    norm_num at hhi
    linarith
  interval_cases a <;> first | rfl | exact absurd hodd (by decide)

/-- alpha_2 = m/2 with m odd, in [39, F_2], forces 79/2. -/
theorem alpha2_odd_half {m : ℤ} (hlo : (39 : ℚ) ≤ m / 2) (hhi : (m : ℚ) / 2 ≤ F 2)
    (hodd : Odd m) : (m : ℚ) / 2 = 79 / 2 := by
  rw [f2_value] at hhi
  have hm1 : 78 ≤ m := by
    by_contra h; push Not at h
    have : (m : ℚ) < 78 := by exact_mod_cast h
    linarith
  have hm2 : m < 81 := by
    by_contra h; push Not at h
    have : (81 : ℚ) ≤ m := by exact_mod_cast h
    norm_num at hhi; linarith
  interval_cases m <;> first | exact absurd hodd (by decide) | norm_num

/-- Predecessor numerator is -1 mod 3 for all t (non-dyadic source). -/
theorem predecessor_num_mod3 (t : ℕ) : (312 * 2 ^ t - 1 : ℤ) % 3 = 2 := by
  have h : (312 : ℤ) % 3 = 0 := by norm_num
  have : (312 * 2 ^ t : ℤ) % 3 = 0 := by
    rw [Int.mul_emod, h]; simp
  omega

theorem forced_chain :
    (3 * (79 / 2 : ℚ) + 1 / 2) / 2 = 119 / 2 ∧
    (3 * (119 / 2 : ℚ) + 1 / 2) / 2 = 179 / 2 ∧
    (3 * (179 / 2 : ℚ) + 1 / 2) / 4 = 269 / 4 ∧
    (3 * (269 / 4 : ℚ) + 1 / 4) / 2 = 101 ∧
    (3 * (101 : ℚ) + 1) / 2 = 152 := by
  norm_num

theorem equality_chain :
    (3 * (39 : ℚ) + 1) / 2 = 59 ∧
    (3 * (59 : ℚ) + 1) / 2 = 89 ∧
    (3 * (89 : ℚ) + 1) / 4 = 67 ∧
    (3 * (67 : ℚ) + 1) / 2 = 101 ∧
    (3 * (101 : ℚ) + 1) / 2 = 152 := by
  norm_num

theorem s2_value : (259 : ℚ) / 279936 = T - 243 / 279936 := by norm_num [T]

theorem deficit_margins :
    (1 : ℚ) / 3456 > 1 / 4608 ∧
    (1 : ℚ) / 2304 = 8 / 18432 ∧
    (8 : ℚ) / 18432 > 7 / 18432 ∧
    (1 : ℚ) / 3456 - 1 / 4608 = 1 / 13824 ∧
    (1 : ℚ) / 2304 - 7 / 18432 = 1 / 18432 := by
  norm_num

#print axioms sum_2_6
#print axioms alpha2_odd_int
#print axioms alpha2_odd_half
#print axioms predecessor_num_mod3

end SharpenedGapFiniteAlgebra
