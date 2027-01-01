import Mathlib

/-!
# Invariant set `S`, entry, and CRT obstruction

Formalizes findings note n-59943a410e. `S = {(H,ξ) : ξ ≠ 0,
v₂(ξ) = 0 if H > 0, v₂(ξ) = H if H < 0, v₂(ξ) ≥ 1 if H = 0}`.
Successors `H' = H + J - I`, `ξ' = (2^J ξ - 2^{H'} + 1)/3`
(`I,J ≥ 1`) stay in `S`; from integer `ξ₀ ≠ 0` every successor
at depth `≥ 1` lies in `S`, so `(2,1/2)`, `(1,0)`, `(0,0)` are
unreachable. For each `s ≥ 2` an odd integer `ξ_s` has
`2ξ_s ≡ 1 (mod 3^{s-1})`, i.e. `ξ_s ≡ 1/2` in `ℤ₃`, so
`(2,ξ_s) ∈ S` while any `R_s` depending only on `ξ mod 3^{s-1}`
cannot distinguish it from `(2,1/2)`.
-/

namespace CollatzConjecture.InvariantSetS

/-- 2-adic valuation on `ℚ`. -/
noncomputable def v2 (ξ : ℚ) : ℤ := padicValRat 2 ξ

/-- Invariant set `S`. -/
def InS (H : ℤ) (ξ : ℚ) : Prop :=
  ξ ≠ 0 ∧ (0 < H → v2 ξ = 0) ∧ (H < 0 → v2 ξ = H) ∧
    (H = 0 → 1 ≤ v2 ξ)

theorem v2_two : v2 (2 : ℚ) = 1 := by
  unfold v2
  have h := padicValRat.self (p := 2) (by norm_num)
  simpa using h

theorem v2_two_pow (n : ℕ) : v2 ((2 : ℚ) ^ n) = n := by
  unfold v2 at *
  rw [padicValRat.pow]
  have h := v2_two
  unfold v2 at h
  rw [h]
  simp

theorem v2_two_zpow (n : ℤ) : v2 ((2 : ℚ) ^ n) = n := by
  unfold v2 at *
  rw [padicValRat.zpow]
  have h := v2_two
  unfold v2 at h
  rw [h]
  simp

theorem v2_mul {ξ η : ℚ} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    v2 (ξ * η) = v2 ξ + v2 η := by
  unfold v2
  exact padicValRat.mul hξ hη

theorem v2_div_three {ξ : ℚ} (hξ : ξ ≠ 0) :
    v2 (ξ / 3) = v2 ξ := by
  have h3 : v2 (3 : ℚ) = 0 := by
    unfold v2
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num,
      padicValRat.of_nat]
    simp [padicValNat]
  rw [div_eq_mul_inv, v2_mul hξ (by norm_num)]
  have : v2 (3 : ℚ)⁻¹ = 0 := by
    unfold v2 at h3 ⊢
    rw [padicValRat.inv, h3]
    simp
  omega

theorem v2_add_eq_min {ξ η : ℚ} (hsum : ξ + η ≠ 0)
    (hξ : ξ ≠ 0) (hη : η ≠ 0) (h : v2 ξ < v2 η) :
    v2 (ξ + η) = v2 ξ := by
  unfold v2 at *
  rw [padicValRat.add_eq_min hsum hξ hη (ne_of_lt h),
    min_eq_left (le_of_lt h)]

theorem v2_neg (ξ : ℚ) : v2 (-ξ) = v2 ξ := by
  unfold v2
  exact padicValRat.neg ξ

/-- `v₂(1 - 2^H) = 0` for `H > 0`, `= H` for `H < 0`. -/
theorem v2_one_sub_two_zpow_pos {H : ℤ} (hH : 0 < H) :
    v2 (1 - (2 : ℚ) ^ H) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, H = n + 1 := ⟨H.toNat - 1, by omega⟩
  have hodd : ¬ (2 : ℤ) ∣ (1 - 2 ^ (n + 1)) := by
    have h : (2 : ℤ) ^ (n + 1) % 2 = 0 := by
      rw [pow_succ]
      omega
    omega
  have heq : (1 : ℚ) - (2 : ℚ) ^ ((n : ℤ) + 1) =
      ((1 - 2 ^ (n + 1) : ℤ) : ℚ) := by
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    push_cast
    ring
  rw [heq]
  unfold v2
  rw [padicValRat.of_int]
  have h : padicValInt 2 (1 - 2 ^ (n + 1)) = 0 :=
    padicValInt.eq_zero_of_not_dvd hodd
  rw [h]
  simp

theorem v2_one_sub_two_zpow_neg {H : ℤ} (hH : H < 0) :
    v2 (1 - (2 : ℚ) ^ H) = H := by
  have hfact : (1 : ℚ) - (2 : ℚ) ^ H =
      (2 : ℚ) ^ H * ((2 : ℚ) ^ (-H) - 1) := by
    rw [mul_sub, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    simp
  rw [hfact, v2_mul (by positivity) (by
    have h1 : (1 : ℚ) < (2 : ℚ) ^ (-H) := by
      rw [one_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)]
      omega
    positivity), v2_two_zpow]
  have hodd : v2 ((2 : ℚ) ^ (-H) - 1) = 0 := by
    have h := v2_one_sub_two_zpow_pos (H := -H) (by omega)
    have heq : (2 : ℚ) ^ (-H) - 1 = -(1 - (2 : ℚ) ^ (-H)) := by ring
    rw [heq]
    unfold v2 at h ⊢
    rw [padicValRat.neg, h]
  omega

/-- Core successor step: given `v₂(2^J ξ) ≥ 1` and
`v₂(2^J ξ) > H'` when `H' < 0` (both supplied by callers),
the successor lies in `S`. -/
theorem successor_inS {H' : ℤ} {J : ℕ} {ξ : ℚ}
    (hξ : ξ ≠ 0)
    (hge : 0 ≤ H' → 1 ≤ v2 ((2 : ℚ) ^ J * ξ))
    (hgt : H' < 0 → H' < v2 ((2 : ℚ) ^ J * ξ)) :
    InS H' (((2 : ℚ) ^ J * ξ - (2 : ℚ) ^ H' + 1) / 3) := by
  set A : ℚ := (2 : ℚ) ^ J * ξ with hA
  set B : ℚ := 1 - (2 : ℚ) ^ H' with hB
  have hsum_eq : (2 : ℚ) ^ J * ξ - (2 : ℚ) ^ H' + 1 = A + B := by
    rw [hA, hB]; ring
  have hAne : A ≠ 0 := by
    rw [hA]
    positivity
  by_cases hH' : 0 < H'
  · have hvB : v2 B = 0 := v2_one_sub_two_zpow_pos hH'
    have hne : A + B ≠ 0 := by
      intro hzero
      have hBA : B = -A := by linarith
      have : v2 B = v2 A := by rw [hBA, v2_neg]
      omega
    have hvsum : v2 (A + B) = 0 := by
      have h := v2_add_eq_min (ξ := B) (η := A)
        (by rw [add_comm]; exact hne) (by
          rw [hB]
          have h1 : (1 : ℚ) < (2 : ℚ) ^ H' := by
            rw [one_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)]
            exact hH'
          exact ne_of_lt (by linarith)) hAne (by omega)
      rw [add_comm] at h
      omega
    refine ⟨by rw [hsum_eq]; positivity, fun _ => ?_,
      fun h => by omega, fun h => by omega⟩
    rw [hsum_eq, v2_div_three hne, hvsum]
  · by_cases hH'0 : H' = 0
    · subst hH'0
      have hB0 : B = 0 := by rw [hB]; norm_num
      have hne : A + B ≠ 0 := by rw [hB0, add_zero]; exact hAne
      refine ⟨by rw [hsum_eq]; positivity, fun h => by omega,
        fun h => by omega, fun _ => ?_⟩
      rw [hsum_eq, v2_div_three hne, hB0, add_zero]
      exact hge (le_refl 0)
    · have hH'neg : H' < 0 := by omega
      have hvB : v2 B = H' := v2_one_sub_two_zpow_neg hH'neg
      have hne : A + B ≠ 0 := by
        intro hzero
        have hBA : B = -A := by linarith
        have : v2 B = v2 A := by rw [hBA, v2_neg]
        have := hgt hH'neg
        omega
      have hvsum : v2 (A + B) = H' := by
        have h := v2_add_eq_min (ξ := B) (η := A)
          (by rw [add_comm]; exact hne) (by
            rw [hB]
            have h1 : (2 : ℚ) ^ H' < 1 := by
              rw [zpow_lt_one_iff_right₀ (by norm_num : (1 : ℚ) < 2)]
              exact hH'neg
            positivity) hAne (by
            have := hgt hH'neg
            omega)
        rw [add_comm] at h
        omega
      refine ⟨by rw [hsum_eq]; positivity, fun h => by omega,
        fun _ => ?_, fun h => by omega⟩
      rw [hsum_eq, v2_div_three hne, hvsum]

/-- Successor invariance of `S`. -/
theorem inS_successor {H : ℤ} {ξ : ℚ} {I J : ℕ}
    (hS : InS H ξ) (hI : 1 ≤ I) (hJ : 1 ≤ J) :
    InS (H + J - I)
      (((2 : ℚ) ^ J * ξ - (2 : ℚ) ^ (H + J - I) + 1) / 3) := by
  obtain ⟨hξ, hpos, hneg, hzero⟩ := hS
  have hvA : v2 ((2 : ℚ) ^ J * ξ) = J + v2 ξ := by
    rw [v2_mul (by positivity) hξ, v2_two_pow]
  apply successor_inS hξ
  · intro hH'
    rw [hvA]
    by_cases hH : 0 < H
    · rw [hpos hH]; omega
    · by_cases hH0 : H = 0
      · have := hzero hH0; omega
      · have hHneg : H < 0 := by omega
        rw [hneg hHneg]; omega
  · intro hH'
    rw [hvA]
    by_cases hH : 0 < H
    · rw [hpos hH]; omega
    · by_cases hH0 : H = 0
      · have := hzero hH0; omega
      · have hHneg : H < 0 := by omega
        rw [hneg hHneg]; omega


/-- Entry: from integer `ξ₀ ≠ 0`, any successor (depth ≥ 1)
lies in `S`. -/
theorem entry_inS {H' : ℤ} {J : ℕ} {ξ₀ : ℤ}
    (hξ : ξ₀ ≠ 0) (hJ : 1 ≤ J) :
    InS H' (((2 : ℚ) ^ J * ξ₀ - (2 : ℚ) ^ H' + 1) / 3) := by
  have hvξ : 0 ≤ v2 (ξ₀ : ℚ) := by
    unfold v2
    rw [padicValRat.of_int]
    positivity
  have hvA : v2 ((2 : ℚ) ^ J * ξ₀) = J + v2 (ξ₀ : ℚ) := by
    rw [v2_mul (by positivity) (by exact_mod_cast hξ), v2_two_pow]
  apply successor_inS (by exact_mod_cast hξ)
  · intro _
    rw [hvA]; omega
  · intro hH'
    rw [hvA]; omega

/-- Unreachable states: `(2,1/2)`, `(1,0)`, `(0,0)` are not in
`S`, hence unreachable after depth ≥ 1 from integer start. -/
theorem not_inS_half : ¬InS 2 (1 / 2) := by
  intro h
  have hv := h.2.1 (by norm_num)
  have : v2 (1 / 2 : ℚ) = -1 := by
    rw [show (1 / 2 : ℚ) = ((2 : ℚ) ^ (-1 : ℤ)) by norm_num,
      v2_two_zpow]
  omega

theorem not_inS_zero (H : ℤ) : ¬InS H 0 := by
  intro h
  exact h.1 rfl

/-- CRT obstruction: for `s ≥ 2`, an odd integer `ξ_s` with
`2ξ_s ≡ 1 (mod 3^{s-1})`. -/
theorem exists_odd_inv_two (s : ℕ) (hs : 2 ≤ s) :
    ∃ ξ : ℤ, Odd ξ ∧ (2 * ξ) % (3 ^ (s - 1) : ℤ) = 1 := by
  set k := s - 1 with hk
  have hk1 : 1 ≤ k := by omega
  have hpow_odd : Odd ((3 : ℤ) ^ k) := Odd.pow ⟨1, by norm_num⟩
  obtain ⟨m, hm⟩ := hpow_odd
  by_cases hpar : Odd ((3 ^ k + 1) / 2 : ℤ)
  · refine ⟨(3 ^ k + 1) / 2, hpar, ?_⟩
    have h1 : 2 * ((3 ^ k + 1) / 2 : ℤ) = 3 ^ k + 1 := by omega
    rw [h1]
    have hpos : (1 : ℤ) < 3 ^ k := by
      have h : (3 : ℤ) ^ 1 ≤ 3 ^ k :=
        pow_le_pow_right₀ (by norm_num) hk1
      omega
    have hmod : ((3 : ℤ) ^ k + 1) % 3 ^ k = 1 := by
      rw [Int.add_emod, Int.emod_self, zero_add, Int.emod_emod]
      exact Int.emod_eq_of_lt (by norm_num) hpos
    exact hmod
  · refine ⟨(3 ^ k + 1) / 2 + 3 ^ k, ?_, ?_⟩
    · have heven : Even ((3 ^ k + 1) / 2 : ℤ) :=
        Int.not_odd_iff_even.mp hpar
      exact heven.add_odd ⟨m, hm⟩
    · have h1 : 2 * ((3 ^ k + 1) / 2 : ℤ) = 3 ^ k + 1 := by omega
      have hpos : (0 : ℤ) < 3 ^ k := by positivity
      have heq : 2 * ((3 ^ k + 1) / 2 + 3 ^ k : ℤ) =
          3 * 3 ^ k + 1 := by omega
      rw [heq]
      have hpos : (1 : ℤ) < 3 ^ k := by
        have h : (3 : ℤ) ^ 1 ≤ 3 ^ k :=
          pow_le_pow_right₀ (by norm_num) hk1
        omega
      have hmod : (3 * (3 : ℤ) ^ k + 1) % 3 ^ k = 1 := by
        rw [Int.add_emod, Int.mul_emod, Int.emod_self, mul_zero,
          Int.zero_emod, zero_add, Int.emod_emod]
        exact Int.emod_eq_of_lt (by norm_num) hpos
      exact hmod

/-- `(2, ξ_s) ∈ S` for odd integer `ξ_s`. -/
theorem inS_two_odd {ξ : ℤ} (hξ : Odd ξ) : InS 2 (ξ : ℚ) := by
  refine ⟨by
      obtain ⟨m, hm⟩ := hξ
      have : ξ ≠ 0 := by omega
      exact_mod_cast this, fun _ => ?_,
    fun h => by omega, fun h => by omega⟩
  unfold v2
  rw [padicValRat.of_int]
  have h : padicValInt 2 ξ = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    obtain ⟨m, hm⟩ := hξ
    omega
  rw [h]
  simp

end CollatzConjecture.InvariantSetS
