import Mathlib

namespace CollatzConjecture
namespace LagForcingSlope

/-- Auxiliary uniqueness: if `3^a * 2^(p+k) = 3^b * 2^p` then `k = 0`
and `a = b`.  Cancel `2^p`; if `k ≥ 1` the left side is even while
`3^b` is odd. -/
theorem aux {a b p k : ℕ} (h : 3 ^ a * 2 ^ (p + k) = 3 ^ b * 2 ^ p) :
    k = 0 ∧ a = b := by
  rw [pow_add] at h
  have h2 : 3 ^ a * 2 ^ k = 3 ^ b := by
    apply Nat.mul_right_cancel (m := 2 ^ p) (pow_pos (by norm_num) p)
    calc (3 ^ a * 2 ^ k) * 2 ^ p = 3 ^ a * (2 ^ p * 2 ^ k) := by ring
    _ = 3 ^ b * 2 ^ p := h
  have hk : k = 0 := by
    by_contra hk
    have hev : Even (2 ^ k) := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [pow_succ']
      exact even_two.mul_right _
    have heven : Even (3 ^ a * 2 ^ k) := hev.mul_left _
    have hodd : Odd (3 ^ b) := Odd.pow (by norm_num)
    rw [← h2] at hodd
    exact Nat.not_even_iff_odd.mpr hodd heven
  subst hk
  simp at h2
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have : (3 : ℕ) ^ a < 3 ^ b := pow_lt_pow_right₀ (by norm_num) hlt
    omega
  · exact heq
  · have : (3 : ℕ) ^ b < 3 ^ a := pow_lt_pow_right₀ (by norm_num) hgt
    omega

/-- Lag-forcing slope lemma (abstract affine form): if the
cross-multiplied affine identity
`(3^(d1+delta) * u + B) * 2^q = (3^d2 * u + D) * 2^p`
holds at two distinct integers `u ≠ v`, then the lags agree:
`p = q` and `d2 = d1 + delta`.  No Step/Q(B)/S-membership is claimed;
the concrete identification is a caller hypothesis. -/
theorem lag_forcing {p q d1 d2 delta : ℕ} {B D u v : ℤ} (huv : u ≠ v)
    (hu : (3 ^ (d1 + delta) * u + B) * 2 ^ q = (3 ^ d2 * u + D) * 2 ^ p)
    (hv : (3 ^ (d1 + delta) * v + B) * 2 ^ q = (3 ^ d2 * v + D) * 2 ^ p) :
    p = q ∧ d2 = d1 + delta := by
  have hsub : (u - v) * ((3 : ℤ) ^ (d1 + delta) * 2 ^ q)
      = (u - v) * ((3 : ℤ) ^ d2 * 2 ^ p) := by
    linear_combination hu - hv
  have hcancel : (3 : ℤ) ^ (d1 + delta) * 2 ^ q = (3 : ℤ) ^ d2 * 2 ^ p :=
    mul_left_cancel₀ (sub_ne_zero.mpr huv) hsub
  have hnat : 3 ^ (d1 + delta) * 2 ^ q = 3 ^ d2 * 2 ^ p := by
    exact_mod_cast hcancel
  rcases le_total p q with hpq | hqp
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpq
    rw [hk] at hnat
    obtain ⟨hk0, hab⟩ := aux hnat
    subst hk0
    simp at hk
    exact ⟨hk.symm, hab.symm⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hqp
    rw [hk] at hnat
    obtain ⟨hk0, hab⟩ := aux hnat.symm
    subst hk0
    simp at hk
    exact ⟨hk, hab⟩

end LagForcingSlope
end CollatzConjecture
