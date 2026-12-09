import Mathlib

namespace CollatzConjecture

/-- If a rational replay has integral endpoint displacements on all high
arcs, its denominator divides the difference of the powers at the total
low grade. The endpoints in the hypotheses are cleared numerators. -/
theorem dimerLowGrade_defect_dvd_of_integralHighSlips {ι : Type*}
    (d plow qlow : ℕ) (s : Finset ι) (p q x y c : ι → ℕ)
    (hodd : Nat.Coprime 2 d)
    (hunit : ∀ i ∈ s, (x i).Coprime d)
    (hslip : ∀ i ∈ s, (d : ℤ) ∣ (x i : ℤ) - (y i : ℤ))
    (haff : ∀ i ∈ s, 2 ^ p i * y i = 3 ^ q i * x i + d * c i)
    (hwhole : (d : ℤ) ∣ (2 : ℤ) ^ (plow + ∑ i ∈ s, p i) -
      (3 : ℤ) ^ (qlow + ∑ i ∈ s, q i)) :
    (d : ℤ) ∣ (2 : ℤ) ^ plow - (3 : ℤ) ^ qlow := by
  classical
  have hhigh : ∀ i ∈ s, (2 : ZMod d) ^ p i = (3 : ZMod d) ^ q i := by
    intro i hi
    have hslip' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr (hslip i hi)
    push_cast at hslip'
    have hxy : (x i : ZMod d) = (y i : ZMod d) := sub_eq_zero.mp hslip'
    have haff' := congrArg (fun a : ℕ => (a : ZMod d)) (haff i hi)
    push_cast at haff'
    rw [ZMod.natCast_self, zero_mul, add_zero, ← hxy] at haff'
    exact ((ZMod.isUnit_iff_coprime (x i) d).mpr (hunit i hi)).mul_left_inj.mp haff'
  have hsum : (2 : ZMod d) ^ (∑ i ∈ s, p i) = (3 : ZMod d) ^ (∑ i ∈ s, q i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl hhigh
  have hwhole' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hwhole
  push_cast at hwhole'
  have hmul := sub_eq_zero.mp hwhole'
  rw [pow_add, pow_add, ← hsum] at hmul
  have hlow := (((ZMod.isUnit_iff_coprime 2 d).mpr hodd).pow _).mul_left_inj.mp hmul
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
  push_cast
  exact sub_eq_zero.mpr hlow

#print axioms dimerLowGrade_defect_dvd_of_integralHighSlips

end CollatzConjecture
