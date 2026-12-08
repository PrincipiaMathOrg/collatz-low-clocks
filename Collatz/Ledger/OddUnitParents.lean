import Collatz.Ledger.MixedDescent

/-!
# Two bounded odd unit parents

Powers of two through exponent six exhaust the units modulo nine. Two of
these choices give a numerator of the form `3 * u + 1` with an odd parent
`u` prime to three. The affine identity certifies all the ordinary clocks.
-/

namespace CollatzConjecture

open Function

private theorem oddUnitParentExponents :
    ∀ r : Fin 9, r.val % 3 ≠ 0 →
      ∃ i j : Fin 7, 0 < i.val ∧ i.val < j.val ∧
        ((2 ^ i.val * r.val) % 9 = 4 ∨ (2 ^ i.val * r.val) % 9 = 7) ∧
        ((2 ^ j.val * r.val) % 9 = 4 ∨ (2 ^ j.val * r.val) % 9 = 7) := by
  decide

private theorem oddUnitParentOfProduct {k z : ℕ} (hk : 0 < k)
    (hmod : (2 ^ k * z) % 9 = 4 ∨ (2 ^ k * z) % 9 = 7) :
    ∃ u : ℕ, Odd u ∧ ¬ 3 ∣ u ∧ 3 * u + 1 = 2 ^ k * z := by
  let P := 2 ^ k * z
  change P % 9 = 4 ∨ P % 9 = 7 at hmod
  have hEven : Even P := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    refine ⟨2 ^ i * z, ?_⟩
    dsimp only [P]
    rw [hi, pow_succ]
    ring
  let u := (P - 1) / 3
  have heq : 3 * u + 1 = P := by
    dsimp only [u]
    omega
  have hodd : Odd u := Nat.odd_iff.mpr (by have hp := Nat.even_iff.mp hEven; omega)
  have hunit : ¬ 3 ∣ u := by
    rintro ⟨v, hv⟩
    omega
  exact ⟨u, hodd, hunit, heq⟩

/-- An odd target prime to three has two distinct odd parents prime to
three, using at most six halvings for either parent. -/
theorem exists_two_odd_unit_parents {z : ℕ} (hz : Odd z) (hunit : ¬ 3 ∣ z) :
    ∃ k₁ k₂ u₁ u₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ ≤ 6 ∧ u₁ < u₂ ∧
      Odd u₁ ∧ Odd u₂ ∧ ¬ 3 ∣ u₁ ∧ ¬ 3 ∣ u₂ ∧
      3 * u₁ + 1 = 2 ^ k₁ * z ∧ 3 * u₂ + 1 = 2 ^ k₂ * z := by
  let r : Fin 9 := ⟨z % 9, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 ≠ 0 := by
    change z % 9 % 3 ≠ 0
    rw [Nat.mod_mod_of_dvd z (by decide : 3 ∣ 9)]
    exact fun h => hunit (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨i, j, hi, hij, himod, hjmod⟩ := oddUnitParentExponents r hr
  have hzmod : z ≡ r.val [MOD 9] := by
    change z % 9 = (z % 9) % 9
    simp
  have hprod (k : ℕ) : (2 ^ k * z) % 9 = (2 ^ k * r.val) % 9 := hzmod.mul_left (2 ^ k)
  obtain ⟨u, hou, huu, hu⟩ := oddUnitParentOfProduct hi (by rw [hprod]; exact himod)
  have hj : 0 < j.val := hi.trans hij
  obtain ⟨v, hov, huv, hv⟩ := oddUnitParentOfProduct hj (by rw [hprod]; exact hjmod)
  have hzpos : 0 < z := by
    have hm := Nat.odd_iff.mp hz
    omega
  have hp : (2 : ℕ) ^ i.val < 2 ^ j.val := by
    have hfactor : 1 < (2 : ℕ) ^ (j.val - i.val) := one_lt_pow₀ (by decide) (by omega)
    rw [show j.val = i.val + (j.val - i.val) by omega, pow_add]
    simpa only [Nat.mul_one] using
      Nat.mul_lt_mul_of_pos_left hfactor (show 0 < (2 : ℕ) ^ i.val by positivity)
  have hmul := Nat.mul_lt_mul_of_pos_right hp hzpos
  have hjbound : j.val ≤ 6 := by have := j.isLt; omega
  exact ⟨i.val, j.val, u, v, hi, hij, hjbound, by omega, hou, hov, huu, huv, hu, hv⟩

/-- Two bounded inverse choices both lead to a genuine forward descent.
The shifted height grows by at least `6 / 5` and at most `128 / 3` in reverse. -/
theorem exists_two_contracting_odd_unit_parents {z : ℕ} (hz : Odd z) (hunit : ¬ 3 ∣ z)
    (hsmall : 4 ≤ z) :
    ∃ k₁ k₂ u₁ u₂ : ℕ, 2 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ ≤ 7 ∧ u₁ < u₂ ∧
      Odd u₁ ∧ Odd u₂ ∧ ¬ 3 ∣ u₁ ∧ ¬ 3 ∣ u₂ ∧
      3 * u₁ + 1 = 2 ^ k₁ * z ∧ 3 * u₂ + 1 = 2 ^ k₂ * z ∧
      6 * (z + 1) ≤ 5 * (u₁ + 1) ∧ 3 * (u₂ + 1) ≤ 128 * (z + 1) := by
  have hfacts {k₁ k₂ u₁ u₂ : ℕ} (h₂ : 2 ≤ k₁) (hk : k₁ < k₂) (h₇ : k₂ ≤ 7)
      (he₁ : 3 * u₁ + 1 = 2 ^ k₁ * z) (he₂ : 3 * u₂ + 1 = 2 ^ k₂ * z) :
      u₁ < u₂ ∧ 6 * (z + 1) ≤ 5 * (u₁ + 1) ∧ 3 * (u₂ + 1) ≤ 128 * (z + 1) := by
    have ha : (2 : ℕ) ^ k₁ < 2 ^ k₂ := Nat.pow_lt_pow_right (by decide) hk
    have hb : 4 ≤ (2 : ℕ) ^ k₁ := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h₂
    have hc : (2 : ℕ) ^ k₂ ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h₇
    have hd := Nat.mul_lt_mul_of_pos_right ha (show 0 < z by omega)
    have he := Nat.mul_le_mul_right z hb
    have hf := Nat.mul_le_mul_right z hc
    omega
  obtain ⟨i, j, u, v, hi, hij, hj, _, hou, hov, huu, huv, hu, hv⟩ :=
    exists_two_odd_unit_parents hz hunit
  by_cases hi₂ : 2 ≤ i
  · have hj₇ : j ≤ 7 := by omega
    obtain ⟨huv', hlow, hhigh⟩ := hfacts hi₂ hij hj₇ hu hv
    exact ⟨i, j, u, v, hi₂, hij, hj₇, huv', hou, hov, huu, huv, hu, hv, hlow, hhigh⟩
  · have hi₁ : i = 1 := by omega
    rw [hi₁] at hu
    norm_num at hu
    have hu' : 3 * (64 * u + 21) + 1 = 2 ^ 7 * z := by norm_num; omega
    have huo' : Odd (64 * u + 21) := Nat.odd_iff.mpr (by omega)
    have huu' : ¬ 3 ∣ 64 * u + 21 := by
      intro h
      apply huu
      have hm := Nat.mod_eq_zero_of_dvd h
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hj₂ : 2 ≤ j := by omega
    have hj₇ : j < 7 := by omega
    obtain ⟨hvu', hlow, hhigh⟩ := hfacts hj₂ hj₇ le_rfl hv hu'
    exact ⟨j, 7, v, 64 * u + 21, hj₂, hj₇, le_rfl, hvu', hov, huo', huv, huu',
      hv, hu', hlow, hhigh⟩

/-- Every positive intermediate state before a prescribed odd affine return is even. -/
theorem collatzIterate_even_of_odd_affine_before_return {z u k : ℕ} (hu : Odd u)
    (heq : 3 * u + 1 = 2 ^ k * z) :
    ∀ j : ℕ, 0 < j → j ≤ k → Even (collatzStep^[j] u) := by
  have hodd : ¬ Even u := (Nat.not_even_iff_odd).mpr hu
  intro j hj hjk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hstep : collatzStep u = 2 ^ k * z := by
    simpa only [collatzStep, ite_eq_right hodd] using heq
  have hsplit : 2 ^ k * z = 2 ^ i * (2 ^ (k - i) * z) := by
    rw [← mul_assoc, ← pow_add, show i + (k - i) = k by omega]
  rw [iterate_succ_apply, hstep, hsplit, iterate_collatzStep_two_pow_mul]
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (show k - i ≠ 0 by omega)
  refine ⟨2 ^ a * z, ?_⟩
  rw [ha, pow_succ]
  ring

/-- The bounded affine identity gives the size bound and realizes the parent in the
ordinary map, with only even intermediate states. -/
theorem odd_affine_parent_bounds_and_clocks {z u k : ℕ} (hu : Odd u) (hk : k ≤ 6)
    (heq : 3 * u + 1 = 2 ^ k * z) :
    u ≤ 64 * z / 3 ∧ collatzStep^[k + 1] u = z ∧
      ∀ j : ℕ, 0 < j → j ≤ k → Even (collatzStep^[j] u) := by
  have hpow : (2 : ℕ) ^ k ≤ 64 := Nat.pow_le_pow_right (by decide) hk
  have hsize := Nat.mul_le_mul_right z hpow
  exact ⟨by omega, iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hu) heq,
    collatzIterate_even_of_odd_affine_before_return hu heq⟩

#print axioms exists_two_contracting_odd_unit_parents

end CollatzConjecture
