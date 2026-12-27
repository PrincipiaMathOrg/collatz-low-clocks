import Mathlib

/- Catalogue helpers thin open set: checker arithmetic slice.
Third staged slice of lean-07f1ac5fe5b7, deepening
CatalogueHelperCore and CatalogueRayCore. The actual labels/checker
data, the inverse search over LowDonors, and the certified
mass/open-class rerun are NOT established here. This file proves the
checker layer a rerun would rely on: a helper label
f = 2098 + 2304 * k has fixed residues mod 256, 32, 12 and 3;
distinct labels differ by at least 2304 and the index k is unique;
affine-in-m labels stay in the class; and the ray
B0 + 2^33*3^8 + 2^30*3^11*m agrees with B0 modulo 27 and modulo
2^30 for every m. Collatz is not proved; neither open step
(noNontrivialCycle, noDivergentOrbit) is discharged. -/

namespace CollatzConjecture.CatalogueCheckerCore

/-- Helper labels have fixed residue 50 modulo 256. -/
theorem label_mod_256 (k : ℕ) : (2098 + 2304 * k) % 256 = 50 := by omega

/-- Helper labels have fixed residue 18 modulo 32. -/
theorem label_mod_32 (k : ℕ) : (2098 + 2304 * k) % 32 = 18 := by omega

/-- Helper labels have fixed residue 10 modulo 12. -/
theorem label_mod_12 (k : ℕ) : (2098 + 2304 * k) % 12 = 10 := by omega

/-- Helper labels are 1 modulo 3. -/
theorem label_mod_3 (k : ℕ) : (2098 + 2304 * k) % 3 = 1 := by omega

/-- The label index is unique: equal labels have equal indices, so a
checker inverse search recovers k from the label. -/
theorem label_index_unique {k l : ℕ}
    (h : 2098 + 2304 * k = 2098 + 2304 * l) : k = l := by omega

/-- Distinct labels differ by at least the gap 2304. -/
theorem label_gap_ge {k l : ℕ} (h : k < l) :
    2098 + 2304 * k + 2304 ≤ 2098 + 2304 * l := by
  have h1 : k + 1 ≤ l := h
  have h2 : 2304 * (k + 1) ≤ 2304 * l := Nat.mul_le_mul_left 2304 h1
  omega

/-- Affine-in-m labels stay in the helper class: if the index is
a + b * m then the label is 2098 mod 2304 for every m. -/
theorem affine_label_mod (a b m : ℕ) :
    (2098 + 2304 * (a + b * m)) % 2304 = 2098 := by omega

/-- The ray agrees with B0 modulo 27 for every m, since both ray
terms carry a factor 3^8 resp. 3^11. -/
theorem ray_mod_27 (B0 m : ℕ) :
    (B0 + 2 ^ 33 * 3 ^ 8 + 2 ^ 30 * 3 ^ 11 * m) % 27 = B0 % 27 := by
  have h1 : 27 ∣ 2 ^ 33 * 3 ^ 8 := ⟨2 ^ 33 * 3 ^ 5, by ring⟩
  have h2 : 27 ∣ 2 ^ 30 * 3 ^ 11 * m := ⟨2 ^ 30 * 3 ^ 8 * m, by ring⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rw [ha, hb]
  omega

/-- The ray agrees with B0 modulo 2^30 for every m, since both ray
terms carry a factor 2^30. -/
theorem ray_mod_two_pow_30 (B0 m : ℕ) :
    (B0 + 2 ^ 33 * 3 ^ 8 + 2 ^ 30 * 3 ^ 11 * m) % 2 ^ 30
      = B0 % 2 ^ 30 := by
  have h1 : 2 ^ 30 ∣ 2 ^ 33 * 3 ^ 8 := ⟨8 * 3 ^ 8, by ring⟩
  have h2 : 2 ^ 30 ∣ 2 ^ 30 * 3 ^ 11 * m := ⟨3 ^ 11 * m, by ring⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rw [ha, hb]
  have h3 : (B0 + 2 ^ 30 * a + 2 ^ 30 * b) % 2 ^ 30 = B0 % 2 ^ 30 := by
    rw [show B0 + 2 ^ 30 * a + 2 ^ 30 * b = B0 + 2 ^ 30 * (a + b) by ring,
      Nat.add_mul_mod_self_left]
  exact h3

/-- Open mass present means certified mass is strictly below total
(hypothesis form for the rerun accounting). -/
theorem certified_lt_of_open_pos {certified openClasses total : ℕ}
    (h : certified + openClasses = total) (hpos : 0 < openClasses) :
    certified < total := by omega

end CollatzConjecture.CatalogueCheckerCore
