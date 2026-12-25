import Mathlib

namespace CollatzConjecture.G2NineCandidateArithmetic

/-!
Exact candidate arithmetic for the `G2 = g1 + g2 = 9` case, with all
hypotheses explicit.  This is abstract integer arithmetic only: it does
not prove `G2 ≤ 8`, finite support for `b0`, prefix determinism, or any
census absence, and it does not discharge either Collatz open step.
-/

/-- If `b1 = 2^g1 * b0 - 1`, `b2 = 2^g2 * b1 - 3` and `g1 + g2 = 9`,
then `b2 = 512 * b0 - 2^g2 - 3`. -/
theorem b2_of_g2_eq_nine (b0 b1 b2 : ℤ) (g1 g2 : ℕ)
    (hb1 : b1 = 2 ^ g1 * b0 - 1) (hb2 : b2 = 2 ^ g2 * b1 - 3)
    (h : g1 + g2 = 9) :
    b2 = 512 * b0 - 2 ^ g2 - 3 := by
  have hpow : (2 : ℤ) ^ g2 * 2 ^ g1 = 512 := by
    rw [← pow_add, add_comm g2 g1, h]
    norm_num
  calc b2 = 2 ^ g2 * (2 ^ g1 * b0 - 1) - 3 := by rw [hb2, hb1]
    _ = (2 ^ g2 * 2 ^ g1) * b0 - 2 ^ g2 - 3 := by ring
    _ = 512 * b0 - 2 ^ g2 - 3 := by rw [hpow]

/-- The stated candidate values: `b0 = 1` with parity-allowed
`g1 ∈ {1, 3, 5, 7}` gives `b2 ∈ {253, 445, 493, 505}` (in that order);
`b0 = 5, g1 = 2` gives `b2 = 2429`; `b0 = 7, g1 = 3` gives `b2 = 3517`.
Each is under the same two-step equations with `g1 + g2 = 9`. -/
theorem candidate_values (b1 b2 : ℤ) (g2 : ℕ) :
    ((b1 = 2 ^ 1 * 1 - 1 → b2 = 2 ^ g2 * b1 - 3 → 1 + g2 = 9 → b2 = 253) ∧
     (b1 = 2 ^ 3 * 1 - 1 → b2 = 2 ^ g2 * b1 - 3 → 3 + g2 = 9 → b2 = 445) ∧
     (b1 = 2 ^ 5 * 1 - 1 → b2 = 2 ^ g2 * b1 - 3 → 5 + g2 = 9 → b2 = 493) ∧
     (b1 = 2 ^ 7 * 1 - 1 → b2 = 2 ^ g2 * b1 - 3 → 7 + g2 = 9 → b2 = 505) ∧
     (b1 = 2 ^ 2 * 5 - 1 → b2 = 2 ^ g2 * b1 - 3 → 2 + g2 = 9 → b2 = 2429) ∧
     (b1 = 2 ^ 3 * 7 - 1 → b2 = 2 ^ g2 * b1 - 3 → 3 + g2 = 9 → b2 = 3517)) := by
  exact ⟨fun hb1 hb2 h => by
      have hg2 : g2 = 8 := by omega
      subst hg2
      norm_num [hb1] at hb2
      omega,
    fun hb1 hb2 h => by
      have hg2 : g2 = 6 := by omega
      subst hg2
      norm_num [hb1] at hb2
      omega,
    fun hb1 hb2 h => by
      have hg2 : g2 = 4 := by omega
      subst hg2
      norm_num [hb1] at hb2
      omega,
    fun hb1 hb2 h => by
      have hg2 : g2 = 2 := by omega
      subst hg2
      norm_num [hb1] at hb2
      omega,
    fun hb1 hb2 h => by
      have hg2 : g2 = 7 := by omega
      subst hg2
      norm_num [hb1] at hb2
      omega,
    fun hb1 hb2 h => by
      have hg2 : g2 = 6 := by omega
      subst hg2
      norm_num [hb1] at hb2
      omega⟩

/-- In `ZMod 3`, `2^g = 1` if `g` is even and `2^g = 2` if `g` is odd. -/
theorem two_pow_zmod3 (g : ℕ) :
    ((2 : ZMod 3)) ^ g = if Even g then 1 else 2 := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  rcases Nat.even_or_odd g with he | ho
  · rw [if_pos he, h2, he.neg_one_pow]
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho), h2, ho.neg_one_pow]

/-- If `b0 ≡ 2 (mod 3)`, `b1 = 2^g1 * b0 - 1` and `3 ∤ b1`, then `g1`
is even. -/
theorem g1_even_of_b0_two_mod_three (b0 b1 : ℤ) (g1 : ℕ)
    (hb0 : (b0 : ZMod 3) = 2) (hb1 : b1 = 2 ^ g1 * b0 - 1)
    (hndvd : ¬ (3 : ℤ) ∣ b1) :
    Even g1 := by
  by_contra hne
  apply hndvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd b1 3).mp
  have hcast : (b1 : ZMod 3) = 2 ^ g1 * (b0 : ZMod 3) - 1 := by
    rw [hb1]; push_cast; ring
  rw [hcast, hb0, two_pow_zmod3, if_neg hne]
  decide

/-- If `b0 ≡ 1 (mod 3)`, `b1 = 2^g1 * b0 - 1` and `3 ∤ b1`, then `g1`
is odd. -/
theorem g1_odd_of_b0_one_mod_three (b0 b1 : ℤ) (g1 : ℕ)
    (hb0 : (b0 : ZMod 3) = 1) (hb1 : b1 = 2 ^ g1 * b0 - 1)
    (hndvd : ¬ (3 : ℤ) ∣ b1) :
    Odd g1 := by
  by_contra hno
  apply hndvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd b1 3).mp
  have hcast : (b1 : ZMod 3) = 2 ^ g1 * (b0 : ZMod 3) - 1 := by
    rw [hb1]; push_cast; ring
  have he : Even g1 := Nat.not_odd_iff_even.mp hno
  rw [hcast, hb0, two_pow_zmod3, if_pos he]
  decide

end CollatzConjecture.G2NineCandidateArithmetic
