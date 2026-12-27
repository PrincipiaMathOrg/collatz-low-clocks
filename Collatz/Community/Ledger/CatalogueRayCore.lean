import Mathlib

/- Catalogue helpers thin open set: ray/mass arithmetic slice.
Second staged slice of lean-07f1ac5fe5b7, deepening
CatalogueHelperCore. Labels/checker data, inverse search over
LowDonors, and certified mass/open-class rerun are NOT established
here. This file proves: exact ray coefficients 2^33*3^8 and
2^30*3^11; both ray terms are divisible by 9, so the ray
B0 + 2^33*3^8 + 2^30*3^11*m is congruent to B0 mod 9 for every m;
helper labels 2098+2304k are strictly increasing in k with gap 2304;
certified/open partition counting. Collatz is not proved; neither
open step is discharged. -/

namespace CollatzConjecture.CatalogueRayCore

theorem ray_coeff_one : (2 : ℕ) ^ 33 * 3 ^ 8 = 56358560858112 := by
  norm_num

theorem ray_coeff_two : (2 : ℕ) ^ 30 * 3 ^ 11 = 190210142896128 := by
  norm_num

/-- First ray term is divisible by 9. -/
theorem ray_term_one_dvd_nine : 9 ∣ (2 : ℕ) ^ 33 * 3 ^ 8 :=
  ⟨2 ^ 33 * 3 ^ 6, by ring⟩

/-- Second ray term is divisible by 9 for every m. -/
theorem ray_term_two_dvd_nine (m : ℕ) :
    9 ∣ (2 : ℕ) ^ 30 * 3 ^ 11 * m :=
  ⟨2 ^ 30 * 3 ^ 9 * m, by ring⟩

/-- The ray is congruent to B0 modulo 9 for every m. -/
theorem ray_mod_nine (B0 m : ℕ) :
    (B0 + 2 ^ 33 * 3 ^ 8 + 2 ^ 30 * 3 ^ 11 * m) % 9 = B0 % 9 := by
  obtain ⟨a, ha⟩ := ray_term_one_dvd_nine
  obtain ⟨b, hb⟩ := ray_term_two_dvd_nine m
  rw [ha, hb]
  omega

/-- Helper labels increase with gap exactly 2304. -/
theorem helper_label_gap (k : ℕ) :
    (2098 + 2304 * (k + 1)) = (2098 + 2304 * k) + 2304 := by ring

/-- Helper labels are strictly monotone in k. -/
theorem helper_label_mono {k l : ℕ} (h : k < l) :
    2098 + 2304 * k < 2098 + 2304 * l := by
  have : 2304 * k < 2304 * l := (Nat.mul_lt_mul_left (show 0 < 2304 by norm_num)).mpr h
  omega

/-- Certified/open partition counting (hypothesis form). -/
theorem mass_partition {certified openClasses total : ℕ}
    (h : certified + openClasses = total) :
    certified ≤ total ∧ openClasses ≤ total := by omega

/-- Open mass vanishes exactly when certified mass is total. -/
theorem open_zero_iff {certified openClasses total : ℕ}
    (h : certified + openClasses = total) :
    openClasses = 0 ↔ certified = total := by omega

end CollatzConjecture.CatalogueRayCore
