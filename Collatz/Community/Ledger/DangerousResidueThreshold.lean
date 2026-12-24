import Mathlib

/-!
# Dangerous-residue i128 threshold lemma (GAP-2 reduction)

Integer arithmetic interface from notes n-98b8d8043a / n-64ebfcb26d.
The `q ≥ 4` condition for a nonzero form is formalized in its exact
divisibility form `81 ∣ form`; no census, DFS, Below, or GAP-2 closure
is claimed.  All bounds are explicit hypotheses.
-/

namespace DangerousResidueThreshold

/-- `81 ∣ 2V - 1` iff `V ≡ 41 (mod 81)`. -/
theorem dvd_two_sub_one_iff (V : ℤ) :
    (81 : ℤ) ∣ 2 * V - 1 ↔ V ≡ 41 [ZMOD 81] := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨k, hk⟩; omega

/-- `81 ∣ 8V - 7` iff `V ≡ 11 (mod 81)`. -/
theorem dvd_eight_sub_seven_iff (V : ℤ) :
    (81 : ℤ) ∣ 8 * V - 7 ↔ V ≡ 11 [ZMOD 81] := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨k, hk⟩; omega

/-- `81 ∣ 8V - 5` iff `V ≡ 31 (mod 81)`. -/
theorem dvd_eight_sub_five_iff (V : ℤ) :
    (81 : ℤ) ∣ 8 * V - 5 ↔ V ≡ 31 [ZMOD 81] := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨k, hk⟩; omega

theorem three_pow_49_gt : (2 : ℕ) ^ 77 < 3 ^ 49 := by norm_num

theorem three_pow_50_gt : (2 : ℕ) ^ 79 < 3 ^ 50 := by norm_num

/-- First threshold: `0 < V < 2^77` and `3^q ≤ 2V - 1`
give `q ≤ 49` and `(2V - 1) * 2^q < 2^127`. -/
theorem threshold_two_sub_one {V q : ℕ} (hV0 : 0 < V) (hV : V < 2 ^ 77)
    (hq : 3 ^ q ≤ 2 * V - 1) :
    q ≤ 49 ∧ (2 * V - 1) * 2 ^ q < 2 ^ 127 := by
  have hform : 2 * V - 1 < 2 ^ 78 := by
    have : 2 * V < 2 ^ 78 := by
      calc 2 * V < 2 * 2 ^ 77 := by omega
      _ = 2 ^ 78 := by ring
    omega
  have hq49 : q ≤ 49 := by
    by_contra h
    push Not at h
    have h1 : (3 : ℕ) ^ 50 ≤ 3 ^ q :=
      Nat.pow_le_pow_right (by norm_num) h
    have h2 : (2 : ℕ) ^ 79 < 2 * V - 1 :=
      lt_of_lt_of_le (lt_of_lt_of_le three_pow_50_gt h1) hq
    have h3 : (2 : ℕ) ^ 78 ≤ 2 ^ 79 :=
      Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  refine ⟨hq49, ?_⟩
  have hpow : (2 : ℕ) ^ q ≤ 2 ^ 49 :=
    Nat.pow_le_pow_right (by norm_num) hq49
  calc (2 * V - 1) * 2 ^ q < 2 ^ 78 * 2 ^ 49 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (mul_lt_mul_of_pos_right hform (by positivity))
    _ = 2 ^ 127 := by ring

/-- Second threshold: `0 < V < 2^75` and `3^q ≤ 8V - 7`
give `q ≤ 49` and `(8V - 7) * 2^q < 2^127`. -/
theorem threshold_eight_sub_seven {V q : ℕ} (hV0 : 0 < V) (hV : V < 2 ^ 75)
    (hq : 3 ^ q ≤ 8 * V - 7) :
    q ≤ 49 ∧ (8 * V - 7) * 2 ^ q < 2 ^ 127 := by
  have hform : 8 * V - 7 < 2 ^ 78 := by
    have : 8 * V < 2 ^ 78 := by
      calc 8 * V < 8 * 2 ^ 75 := by omega
      _ = 2 ^ 78 := by ring
    omega
  have hq49 : q ≤ 49 := by
    by_contra h
    push Not at h
    have h1 : (3 : ℕ) ^ 50 ≤ 3 ^ q :=
      Nat.pow_le_pow_right (by norm_num) h
    have h2 : (2 : ℕ) ^ 79 < 8 * V - 7 :=
      lt_of_lt_of_le (lt_of_lt_of_le three_pow_50_gt h1) hq
    have h3 : (2 : ℕ) ^ 78 ≤ 2 ^ 79 :=
      Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  refine ⟨hq49, ?_⟩
  have hpow : (2 : ℕ) ^ q ≤ 2 ^ 49 :=
    Nat.pow_le_pow_right (by norm_num) hq49
  calc (8 * V - 7) * 2 ^ q < 2 ^ 78 * 2 ^ 49 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (mul_lt_mul_of_pos_right hform (by positivity))
    _ = 2 ^ 127 := by ring

/-- Third threshold: `0 < V < 2^74` and `3^q ≤ 8V - 5`
give `q ≤ 48` and `2 * (8V - 5) * 2^q < 2^127`. -/
theorem threshold_eight_sub_five {V q : ℕ} (hV0 : 0 < V) (hV : V < 2 ^ 74)
    (hq : 3 ^ q ≤ 8 * V - 5) :
    q ≤ 48 ∧ 2 * (8 * V - 5) * 2 ^ q < 2 ^ 127 := by
  have hform : 8 * V - 5 < 2 ^ 77 := by
    have : 8 * V < 2 ^ 77 := by
      calc 8 * V < 8 * 2 ^ 74 := by omega
      _ = 2 ^ 77 := by ring
    omega
  have hq48 : q ≤ 48 := by
    by_contra h
    push Not at h
    have h1 : (3 : ℕ) ^ 49 ≤ 3 ^ q :=
      Nat.pow_le_pow_right (by norm_num) h
    have h2 : (2 : ℕ) ^ 77 < 8 * V - 5 :=
      lt_of_lt_of_le (lt_of_lt_of_le three_pow_49_gt h1) hq
    omega
  refine ⟨hq48, ?_⟩
  have hpow : (2 : ℕ) ^ q ≤ 2 ^ 48 :=
    Nat.pow_le_pow_right (by norm_num) hq48
  have hstep : 2 * (8 * V - 5) * 2 ^ q < 2 ^ 126 := by
    have h2form : 2 * (8 * V - 5) < 2 ^ 78 := by omega
    calc 2 * (8 * V - 5) * 2 ^ q < 2 ^ 78 * 2 ^ 48 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (mul_lt_mul_of_pos_right h2form (by positivity))
      _ = 2 ^ 126 := by ring
  have h126 : (2 : ℕ) ^ 126 < 2 ^ 127 := by
    apply Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  omega

/-- Non-dangerous case: if the valuation exponent is at most `3`
and `V < 2^105`, each shifted intermediate is `< 2^112`. -/
theorem intermediate_lt_of_q_le_three {V q : ℕ} (hV : V < 2 ^ 105)
    (hq : q ≤ 3) :
    (2 * V - 1) * 2 ^ q < 2 ^ 112 ∧
    (8 * V - 7) * 2 ^ q < 2 ^ 112 ∧
    2 * (8 * V - 5) * 2 ^ q < 2 ^ 112 ∧
    16 * V - 10 < 2 ^ 112 ∧
    4 * V - 2 < 2 ^ 112 := by
  have hpow : (2 : ℕ) ^ q ≤ 2 ^ 3 :=
    Nat.pow_le_pow_right (by norm_num) hq
  have h112 : (2 : ℕ) ^ 109 < 2 ^ 112 ∧ (2 : ℕ) ^ 111 < 2 ^ 112 := by
    constructor <;> apply Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hform : 2 * V - 1 < 2 ^ 106 := by
      have : 2 * V < 2 ^ 106 := by
        calc 2 * V < 2 * 2 ^ 105 := by omega
        _ = 2 ^ 106 := by ring
      omega
    calc (2 * V - 1) * 2 ^ q < 2 ^ 106 * 2 ^ 3 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (mul_lt_mul_of_pos_right hform (by positivity))
      _ = 2 ^ 109 := by ring
      _ < 2 ^ 112 := h112.1
  · have hform : 8 * V - 7 < 2 ^ 108 := by
      have : 8 * V < 2 ^ 108 := by
        calc 8 * V < 8 * 2 ^ 105 := by omega
        _ = 2 ^ 108 := by ring
      omega
    calc (8 * V - 7) * 2 ^ q < 2 ^ 108 * 2 ^ 3 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (mul_lt_mul_of_pos_right hform (by positivity))
      _ = 2 ^ 111 := by ring
      _ < 2 ^ 112 := h112.2
  · have hform : 2 * (8 * V - 5) < 2 ^ 109 := by
      have : 16 * V < 2 ^ 109 := by
        calc 16 * V < 16 * 2 ^ 105 := by omega
        _ = 2 ^ 109 := by ring
      omega
    calc 2 * (8 * V - 5) * 2 ^ q < 2 ^ 109 * 2 ^ 3 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (mul_lt_mul_of_pos_right hform (by positivity))
      _ = 2 ^ 112 := by ring
  · have : 16 * V < 2 ^ 109 := by
      calc 16 * V < 16 * 2 ^ 105 := by omega
      _ = 2 ^ 109 := by ring
    omega
  · have : 4 * V < 2 ^ 107 := by
      calc 4 * V < 4 * 2 ^ 105 := by omega
      _ = 2 ^ 107 := by ring
    have h107 : (2 : ℕ) ^ 107 < 2 ^ 112 :=
      Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega

#print axioms dvd_two_sub_one_iff
#print axioms threshold_two_sub_one
#print axioms threshold_eight_sub_seven
#print axioms threshold_eight_sub_five
#print axioms intermediate_lt_of_q_le_three

end DangerousResidueThreshold
