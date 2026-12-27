import Mathlib

namespace CollatzConjecture.Eq1SplitCongruence

/-- Split identity: a split quantity `K = a + b` is congruent modulo
`2 ^ t` to the sum of the residues of its parts. -/
theorem split_modEq_pow_two {K a b ra rb t : ℕ} (hK : K = a + b)
    (ha : a ≡ ra [MOD 2 ^ t]) (hb : b ≡ rb [MOD 2 ^ t]) :
    K ≡ ra + rb [MOD 2 ^ t] := by
  rw [hK]
  exact ha.add hb

/-- Split identity modulo `3 ^ o`: a split quantity `K = a + b` is
congruent modulo `3 ^ o` to the sum of the residues of its parts. -/
theorem split_modEq_pow_three {K a b ra rb o : ℕ} (hK : K = a + b)
    (ha : a ≡ ra [MOD 3 ^ o]) (hb : b ≡ rb [MOD 3 ^ o]) :
    K ≡ ra + rb [MOD 3 ^ o] := by
  rw [hK]
  exact ha.add hb

/-- Separation form: the two congruences of a split quantity, modulo
`2 ^ t` and modulo `3 ^ o`, hold simultaneously and independently;
neither modulus' residue condition interferes with the other. -/
theorem split_congruence_separation {K a b ra rb sa sb t o : ℕ}
    (hK : K = a + b)
    (ha2 : a ≡ ra [MOD 2 ^ t]) (hb2 : b ≡ rb [MOD 2 ^ t])
    (ha3 : a ≡ sa [MOD 3 ^ o]) (hb3 : b ≡ sb [MOD 3 ^ o]) :
    K ≡ ra + rb [MOD 2 ^ t] ∧ K ≡ sa + sb [MOD 3 ^ o] :=
  ⟨split_modEq_pow_two hK ha2 hb2, split_modEq_pow_three hK ha3 hb3⟩

/-- If both parts vanish modulo `2 ^ t`, the split quantity vanishes
modulo `2 ^ t`. -/
theorem split_modEq_zero_pow_two {K a b t : ℕ} (hK : K = a + b)
    (ha : a ≡ 0 [MOD 2 ^ t]) (hb : b ≡ 0 [MOD 2 ^ t]) :
    K ≡ 0 [MOD 2 ^ t] := by
  have h := split_modEq_pow_two hK ha hb
  simpa using h

/-- If both parts vanish modulo `3 ^ o`, the split quantity vanishes
modulo `3 ^ o`. -/
theorem split_modEq_zero_pow_three {K a b o : ℕ} (hK : K = a + b)
    (ha : a ≡ 0 [MOD 3 ^ o]) (hb : b ≡ 0 [MOD 3 ^ o]) :
    K ≡ 0 [MOD 3 ^ o] := by
  have h := split_modEq_pow_three hK ha hb
  simpa using h

/-- The moduli are coprime: `2 ^ t` and `3 ^ o` share no prime
factor, so the two congruence conditions are independent. -/
theorem coprime_pow_two_pow_three (t o : ℕ) :
    Nat.Coprime (2 ^ t) (3 ^ o) :=
  Nat.Coprime.pow t o (by norm_num)

/-- Uniqueness/separation: two quantities agreeing modulo `2 ^ t`
and modulo `3 ^ o` agree modulo the product `2 ^ t * 3 ^ o`. -/
theorem modEq_prod_of_modEq_pow_two_pow_three {x y t o : ℕ}
    (h2 : x ≡ y [MOD 2 ^ t]) (h3 : x ≡ y [MOD 3 ^ o]) :
    x ≡ y [MOD 2 ^ t * 3 ^ o] := by
  rcases le_total x y with hle | hle
  · have d2 : 2 ^ t ∣ y - x := (Nat.modEq_iff_dvd' hle).mp h2
    have d3 : 3 ^ o ∣ y - x := (Nat.modEq_iff_dvd' hle).mp h3
    exact (Nat.modEq_iff_dvd' hle).mpr
      ((coprime_pow_two_pow_three t o).mul_dvd_of_dvd_of_dvd d2 d3)
  · have d2 : 2 ^ t ∣ x - y := (Nat.modEq_iff_dvd' hle).mp h2.symm
    have d3 : 3 ^ o ∣ x - y := (Nat.modEq_iff_dvd' hle).mp h3.symm
    exact ((Nat.modEq_iff_dvd' hle).mpr
      ((coprime_pow_two_pow_three t o).mul_dvd_of_dvd_of_dvd d2 d3)).symm

end CollatzConjecture.Eq1SplitCongruence
