import Mathlib

/-!
# First-q junction v3 arithmetic

Exact arithmetic only: the 3-adic valuation of `7856 * 64^p + 1` by
`p mod 3`, and the companion divisibility `27 ∣ 31424 * 64^p - 5`.
No word, cylinder, or Below statement is claimed.
-/

namespace FirstQJunctionV3

/-- `64^p` modulo `27` depends only on `p mod 3`, since `64^3 ≡ 1 [MOD 27]`. -/
theorem pow64_mod27 (p : ℕ) : (64 : ℕ) ^ p % 27 = 64 ^ (p % 3) % 27 := by
  have h1 : (64 ^ 3 : ℕ) ≡ 1 [MOD 27] := by decide
  have hsplit : (64 : ℕ) ^ p = (64 ^ 3) ^ (p / 3) * 64 ^ (p % 3) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hmod : (64 : ℕ) ^ p ≡ 64 ^ (p % 3) [MOD 27] := by
    rw [hsplit]
    have := (h1.pow (p / 3)).mul (Nat.ModEq.refl (64 ^ (p % 3)))
    simpa using this
  exact hmod

/-- The residue of `7856 * 64^p + 1` modulo `27`, by `p mod 3`. -/
theorem main_mod27 (p : ℕ) :
    (7856 * 64 ^ p + 1) % 27 = (7856 * 64 ^ (p % 3) + 1) % 27 := by
  have hmod : 7856 * 64 ^ p + 1 ≡ 7856 * 64 ^ (p % 3) + 1 [MOD 27] :=
    ((Nat.ModEq.refl 7856).mul (pow64_mod27 p)).add (Nat.ModEq.refl 1)
  exact hmod

/-- For `p % 3 = 0`, `27` divides `7856 * 64^p + 1`. -/
theorem dvd27_of_mod3_eq_zero {p : ℕ} (hp : p % 3 = 0) :
    27 ∣ 7856 * 64 ^ p + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, main_mod27, hp]
  decide

/-- For `p % 3 ≠ 0`, `9` divides but `27` does not divide `7856 * 64^p + 1`. -/
theorem nine_dvd_not_dvd27 {p : ℕ} (hp : p % 3 ≠ 0) :
    9 ∣ 7856 * 64 ^ p + 1 ∧ ¬ 27 ∣ 7856 * 64 ^ p + 1 := by
  have hr : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have h27 := main_mod27 p
  rcases hr with hr | hr <;> rw [hr] at h27 <;> norm_num at h27 <;> omega

/-- Exact valuation: for `p % 3 ≠ 0`, `padicValNat 3 (7856 * 64^p + 1) = 2`. -/
theorem padicValNat_eq_two {p : ℕ} (hp : p % 3 ≠ 0) :
    padicValNat 3 (7856 * 64 ^ p + 1) = 2 := by
  obtain ⟨h9, h27⟩ := nine_dvd_not_dvd27 hp
  have hX0 : 7856 * 64 ^ p + 1 ≠ 0 := by positivity
  have hprime : Nat.Prime 3 := by norm_num
  have hf : (7856 * 64 ^ p + 1).factorization 3 =
      padicValNat 3 (7856 * 64 ^ p + 1) := by
    first
      | exact (Nat.factorization_def _ hprime).trans
          (by first | rfl | (unfold padicValNat; simp [hX0]) |
            simp [padicValNat, hX0])
      | simp [Nat.factorization_def _ hprime, padicValNat, hX0]
      | rw [Nat.factorization_def _ hprime]; unfold padicValNat; simp [hX0]
  rw [← hf]
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    apply h27
    have h27dvd : 3 ^ 3 ∣ 7856 * 64 ^ p + 1 :=
      (hprime.pow_dvd_iff_le_factorization hX0).mpr hlt
    norm_num at h27dvd
    exact h27dvd
  · have h9dvd : 3 ^ 2 ∣ 7856 * 64 ^ p + 1 := by
      norm_num
      exact h9
    exact (hprime.pow_dvd_iff_le_factorization hX0).mp h9dvd

/-- Companion A3 variant: `27 ∣ (31424 * 64^p - 5 : ℤ)` iff `p % 3 = 2`. -/
theorem companion_dvd27_iff (p : ℕ) :
    (27 : ℤ) ∣ (31424 * 64 ^ p - 5 : ℤ) ↔ p % 3 = 2 := by
  have hpos : 5 ≤ 31424 * 64 ^ p := by
    calc (5 : ℕ) ≤ 31424 * 1 := by norm_num
      _ ≤ 31424 * 64 ^ p := by
          apply Nat.mul_le_mul_left
          exact Nat.one_le_pow _ _ (by norm_num)
  have hnat : (27 : ℤ) ∣ (31424 * 64 ^ p - 5 : ℤ) ↔
      27 ∣ 31424 * 64 ^ p - 5 := by
    have e : (31424 * 64 ^ p - 5 : ℤ) = ((31424 * 64 ^ p - 5 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hpos]
      push_cast
      ring
    rw [e]
    exact Int.ofNat_dvd
  rw [hnat]
  have hmod : (31424 * 64 ^ p) % 27 = (31424 * 64 ^ (p % 3)) % 27 := by
    have h : 31424 * 64 ^ p ≡ 31424 * 64 ^ (p % 3) [MOD 27] :=
      (Nat.ModEq.refl 31424).mul (pow64_mod27 p)
    exact h
  have hr : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at hmod ⊢ <;>
    norm_num at hmod <;> omega

end FirstQJunctionV3
