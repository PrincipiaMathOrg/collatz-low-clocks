import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CollatzConjecture.PhysicalShadowPlacement

/-- The congruence for the right chart arm contains a cofinal arithmetic ray
of odd multiples of nine, with the first parameter above any given bound. -/
theorem cofinal_chart (p t r L : ℕ) (ht : 0 < t) (hr : r < 2 ^ t) (odd : Odd r) :
    ∃ s : ℕ, ∀ n : ℕ, let u := 9 * (s + 2 ^ t * n)
      L < u ∧ Odd u ∧ (3 ^ p * u) % 2 ^ t = r := by
  let a := 3 ^ p * 9
  have ha : Odd a := (show Odd (3 : ℕ) by decide).pow.mul (by decide)
  obtain ⟨v, _, hv⟩ := Nat.exists_mul_mod_eq_of_coprime r
    (ha.coprime_two_right.pow_right t) (pow_ne_zero t (by decide))
  let s := v + 2 ^ t * (L + 1)
  refine ⟨s, ?_⟩
  intro n
  let u := 9 * (s + 2 ^ t * n)
  have congr : Nat.ModEq (2 ^ t) (3 ^ p * u) r := calc
    3 ^ p * u = 2 ^ t * (a * (L + 1 + n)) + a * v := by dsimp [u, s, a]; ring
    _ ≡ a * v [MOD 2 ^ t] := Nat.ModEq.modulus_mul_add
    _ ≡ r [MOD 2 ^ t] := hv
  have hu : Odd u := by
    have modTwo := congr.of_dvd (show 2 ∣ (2 : ℕ) ^ t from dvd_pow_self 2 ht.ne')
    have oddProd : Odd (3 ^ p * u) := Nat.odd_iff.mpr (Eq.trans modTwo (Nat.odd_iff.mp odd))
    exact (Nat.odd_mul.mp oddProd).2
  have larger : L < u := by
    have growth : L + 1 ≤ 2 ^ t * (L + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t)
    dsimp [u, s]
    omega
  exact ⟨larger, hu, Eq.trans congr (Nat.mod_eq_of_lt hr)⟩

private theorem positive_multiple_to_row (J h u : ℕ) (hJ : 10 ≤ J) (hu : 0 < u)
    (h9 : 9 ∣ u) : ∃ q : ℕ, 0 < q ∧ 2 ^ (J + h) * u = 9216 * q := by
  obtain ⟨v, rfl⟩ := h9
  refine ⟨2 ^ (J + h - 10) * v, Nat.mul_pos (Nat.two_pow_pos _) (by omega), ?_⟩
  calc
    _ = 2 ^ (10 + (J + h - 10)) * (9 * v) := by
      rw [show 10 + (J + h - 10) = J + h by omega]
    _ = _ := by rw [pow_add]; norm_num; ring

private theorem exact_height {H u b : ℕ} (hu : Odd u) (hb : b ≤ 2 ^ H * u) :
    (2 ^ H * u - b + b).factorization 2 = H := by
  have hmod := Nat.odd_iff.mp hu
  have hu0 : u ≠ 0 := by omega
  have hnot : ¬ 2 ∣ u := by omega
  rw [Nat.sub_add_cancel hb, Nat.factorization_mul (pow_ne_zero _ (by decide)) hu0,
    Nat.prime_two.factorization_pow, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnot, Nat.add_zero]

/-- The physical point in the 224 chart has original own height three. -/
theorem row224 (h u : ℕ) (hu : 0 < u) (h9 : 9 ∣ u) (odd : Odd u) :
    let B := 2 ^ (51 + h) * u - 908
    (B + 908).factorization 2 = 51 + h ∧
      ∃ k n : ℕ, B = 244 + 288 * k ∧ Odd n ∧ 56 + 72 * k = 2 ^ 3 * n ∧
        ¬ ((3 : ℕ) = 20 ∨ 22 ≤ 3) := by
  obtain ⟨q, hq, eq⟩ := positive_multiple_to_row 51 h u (by decide) hu h9
  have cap : 908 ≤ 2 ^ (51 + h) * u := by omega
  refine ⟨exact_height odd cap, 32 * q - 4, 288 * q - 29, ?_⟩
  rw [eq, Nat.odd_iff]
  norm_num
  omega

/-- The physical point in the 303 chart has original own height four. -/
theorem row303 (h u : ℕ) (hu : 0 < u) (h9 : 9 ∣ u) (odd : Odd u) :
    let B := 2 ^ (58 + h) * u - 485
    (B + 485).factorization 2 = 58 + h ∧
      ∃ k n : ℕ, B = 91 + 144 * k ∧ Odd n ∧ 272 + 432 * k = 2 ^ 4 * n ∧
        ¬ ((4 : ℕ) = 37 ∨ 4 = 39 ∨ 41 ≤ 4) := by
  obtain ⟨q, hq, eq⟩ := positive_multiple_to_row 58 h u (by decide) hu h9
  have cap : 485 ≤ 2 ^ (58 + h) * u := by omega
  refine ⟨exact_height odd cap, 64 * q - 4, 1728 * q - 91, ?_⟩
  rw [eq, Nat.odd_iff]
  norm_num
  omega

/-- The physical point in the 314 chart has original own height one. -/
theorem row314 (h u : ℕ) (hu : 0 < u) (h9 : 9 ∣ u) (odd : Odd u) :
    let B := 2 ^ (82 + h) * u - 5102
    (B + 5102).factorization 2 = 82 + h ∧
      ∃ k n : ℕ, B = 82 + 288 * k ∧ Odd n ∧ 46 + 162 * k = 2 ^ 1 * n ∧
        ¬ ((1 : ℕ) = 38 ∨ 1 = 40 ∨ 42 ≤ 1) := by
  obtain ⟨q, hq, eq⟩ := positive_multiple_to_row 82 h u (by decide) hu h9
  have cap : 5102 ≤ 2 ^ (82 + h) * u := by omega
  refine ⟨exact_height odd cap, 32 * q - 18, 2592 * q - 1435, ?_⟩
  rw [eq, Nat.odd_iff]
  norm_num
  omega

/-- The 224 chart's congruence has arbitrarily large odd cofactors. -/
theorem row224_cofinal (h L : ℕ) : ∃ s : ℕ, ∀ n : ℕ,
    let u := 9 * (s + 2 ^ 32 * n)
    L < u ∧ Odd u ∧ (3 ^ (h + 26) * u) % 2 ^ 32 = 818748825 :=
  cofinal_chart (h + 26) 32 818748825 L (by decide) (by decide) (by decide)

/-- The 303 chart's congruence has arbitrarily large odd cofactors. -/
theorem row303_cofinal (h L : ℕ) : ∃ s : ℕ, ∀ n : ℕ,
    let u := 9 * (s + 2 ^ 18 * n)
    L < u ∧ Odd u ∧ (3 ^ (h + 31) * u) % 2 ^ 18 = 7971 :=
  cofinal_chart (h + 31) 18 7971 L (by decide) (by decide) (by decide)

/-- The 314 chart's congruence has arbitrarily large odd cofactors. -/
theorem row314_cofinal (h L : ℕ) : ∃ s : ℕ, ∀ n : ℕ,
    let u := 9 * (s + 2 ^ 54 * n)
    L < u ∧ Odd u ∧ (3 ^ (h + 44) * u) % 2 ^ 54 = 5054203067273963 :=
  cofinal_chart (h + 44) 54 5054203067273963 L (by decide) (by decide) (by decide)

#print axioms row224
#print axioms row303
#print axioms row314
#print axioms row224_cofinal
#print axioms row303_cofinal
#print axioms row314_cofinal

end CollatzConjecture.PhysicalShadowPlacement
