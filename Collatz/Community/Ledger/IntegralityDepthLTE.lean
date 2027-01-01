import Mathlib.Tactic

/-!
# Integrality-depth ball and LTE trailing evens

Part `lean-0a624547e624`, from note `n-ec93c4ef14`.

Explicit definitions: affine numerator `a + u*t` over denominator
`3^P`, `3 ∤ u`, integral iff `3^P ∣ a + u*t` in `ℤ`; trailing-even
count `E ≥ 1`, `U = 2^E - 1`, `s` with `3^s ∣ U`.

Integral parameters form exactly a depth-`P` ball
`t ≡ t₀ [ZMOD 3^P]`; inside a compatible depth-`D` ball the integral
parameters are one sub-ball of index `3^(P-D)`.  Also
`3 ∣ 2^E - 1 ↔ Even E` and `9 ∣ 2^E - 1 ↔ 6 ∣ E`, so `s ≥ 1`
forces `E ≥ 2` and `s ≥ 2` forces `E ≥ 6` (hence `≥ 4`).
-/

namespace CollatzConjecture.IntegralityDepthLTE

def IntegralAt (a u : ℤ) (P : ℕ) (t : ℤ) : Prop :=
  (3 : ℤ) ^ P ∣ a + u * t

theorem coprime_three_pow {u : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (P : ℕ) :
    IsCoprime u ((3 : ℤ) ^ P) := by
  have hprime : Prime (3 : ℤ) := by norm_num
  have h1 : IsCoprime u 3 :=
    (hprime.coprime_iff_not_dvd.mpr hu).symm
  exact h1.pow_right

theorem integralAt_iff_modEq {a u t₀ t : ℤ} {P : ℕ}
    (hu : ¬ (3 : ℤ) ∣ u) (h0 : IntegralAt a u P t₀) :
    IntegralAt a u P t ↔ t ≡ t₀ [ZMOD (3 : ℤ) ^ P] := by
  unfold IntegralAt at h0 ⊢
  constructor
  · intro ht
    have hdvd : (3 : ℤ) ^ P ∣ u * (t - t₀) := by
      have h := dvd_sub ht h0
      convert h using 1
      ring
    have hcop := coprime_three_pow hu P
    have hdvd' : (3 : ℤ) ^ P ∣ t - t₀ :=
      hcop.symm.dvd_of_dvd_mul_left hdvd
    apply (Int.modEq_iff_dvd).mpr
    convert dvd_neg.mpr hdvd' using 1
    ring
  · intro hmod
    have hdvd0 : (3 : ℤ) ^ P ∣ t₀ - t := (Int.modEq_iff_dvd).mp hmod
    have hdvd : (3 : ℤ) ^ P ∣ t - t₀ := by
      convert dvd_neg.mpr hdvd0 using 1
      ring
    have h1 : (3 : ℤ) ^ P ∣ u * (t - t₀) := Dvd.dvd.mul_left hdvd u
    have h2 := dvd_add h0 h1
    convert h2 using 1
    ring

/-- Inside a compatible depth-`D` ball, integrality is one sub-ball
of index `3^(P-D)`. -/
theorem integralAt_ball_iff {a u t₀ y : ℤ} {D P : ℕ}
    (hu : ¬ (3 : ℤ) ∣ u) (hDP : D ≤ P)
    (h0 : IntegralAt a u P t₀) :
    IntegralAt a u P (t₀ + (3 : ℤ) ^ D * y) ↔
      (3 : ℤ) ^ (P - D) ∣ y := by
  have hsplit : (3 : ℤ) ^ P = (3 : ℤ) ^ D * (3 : ℤ) ^ (P - D) := by
    rw [← pow_add]
    congr 1
    omega
  constructor
  · intro ht
    have hmod := (integralAt_iff_modEq (t := t₀ + (3 : ℤ) ^ D * y)
      hu h0).mp ht
    have hdvd0 : (3 : ℤ) ^ P ∣ t₀ - (t₀ + (3 : ℤ) ^ D * y) :=
      (Int.modEq_iff_dvd).mp hmod
    have hdvd : (3 : ℤ) ^ P ∣ (3 : ℤ) ^ D * y := by
      convert dvd_neg.mpr hdvd0 using 1
      ring
    rw [hsplit] at hdvd
    exact (mul_dvd_mul_iff_left
      (by positivity : (3 : ℤ) ^ D ≠ 0)).mp hdvd
  · intro hdvd
    apply (integralAt_iff_modEq (t := t₀ + (3 : ℤ) ^ D * y) hu h0).mpr
    apply (Int.modEq_iff_dvd).mpr
    have h1 : (3 : ℤ) ^ P ∣ (3 : ℤ) ^ D * y := by
      rw [hsplit]
      exact mul_dvd_mul_left _ hdvd
    convert dvd_neg.mpr h1 using 1
    ring

theorem integralAt_exists {a u t₀ t : ℤ} {P : ℕ}
    (hu : ¬ (3 : ℤ) ∣ u) (h0 : IntegralAt a u P t₀) :
    IntegralAt a u P t ↔ ∃ z : ℤ, t = t₀ + (3 : ℤ) ^ P * z := by
  constructor
  · intro ht
    have hdvd : (3 : ℤ) ^ P ∣ t₀ - t :=
      (Int.modEq_iff_dvd).mp ((integralAt_iff_modEq hu h0).mp ht)
    obtain ⟨z, hz⟩ := hdvd
    exact ⟨-z, by linear_combination -hz⟩
  · rintro ⟨z, rfl⟩
    have h := integralAt_ball_iff (D := P) (y := z) hu le_rfl h0
    rw [Nat.sub_self, pow_zero] at h
    exact h.mpr (one_dvd z)

theorem three_dvd_two_pow_sub_one_iff {E : ℕ} (hE : 1 ≤ E) :
    3 ∣ 2 ^ E - 1 ↔ Even E := by
  constructor
  · intro hdvd
    by_contra hodd
    obtain ⟨m, hm⟩ : ∃ m, E = 2 * m + 1 := by
      rcases Nat.even_or_odd E with he | ho
      · exact absurd he hodd
      · obtain ⟨m, hm⟩ := ho
        exact ⟨m, by omega⟩
    subst hm
    have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
      have h1 : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
        rw [pow_succ, pow_mul]
        ring
      rw [h1]
      have h2 : 4 ^ m % 3 = 1 := by
        have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
        have := this.pow m
        simpa [Nat.ModEq] using this
      omega
    have hpos : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨k, hk⟩ := hdvd
    omega
  · rintro ⟨m, hm⟩
    have hE2 : E = 2 * m := by omega
    subst hE2
    have h1 : 2 ^ (2 * m) = 4 ^ m := by
      rw [pow_mul]
      norm_num
    rw [h1]
    have h2 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have h3 := h2.pow m
    have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
    exact (Nat.modEq_iff_dvd' hpos).mp (by simpa [Nat.ModEq] using h3.symm)

theorem nine_dvd_two_pow_sub_one_iff {E : ℕ} (hE : 1 ≤ E) :
    9 ∣ 2 ^ E - 1 ↔ 6 ∣ E := by
  constructor
  · intro hdvd
    have hmod : 2 ^ E % 9 = 1 := by
      obtain ⟨k, hk⟩ := hdvd
      have hpos : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hr : E % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hsplit : 2 ^ E = 64 ^ (E / 6) * 2 ^ (E % 6) := by
      conv_lhs => rw [← Nat.div_add_mod E 6]
      rw [pow_add, pow_mul]
      ring
    have h64 : 64 ^ (E / 6) % 9 = 1 := by
      have h1 : (64 : ℕ) ≡ 1 [MOD 9] := by decide
      have h2 := h1.pow (E / 6)
      simpa [Nat.ModEq] using h2
    interval_cases hr6 : E % 6 <;> simp_all [hsplit] <;> omega
  · rintro ⟨m, hm⟩
    subst hm
    have h1 : 2 ^ (6 * m) = 64 ^ m := by
      rw [pow_mul]
      norm_num
    rw [h1]
    have h2 : (64 : ℕ) ≡ 1 [MOD 9] := by decide
    have h3 := h2.pow m
    have hpos : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
    exact (Nat.modEq_iff_dvd' hpos).mp (by simpa [Nat.ModEq] using h3.symm)

/-- `s ≥ 1` forces at least two trailing evens. -/
theorem trailing_ge_two {E s : ℕ} (hE : 1 ≤ E) (hs : 1 ≤ s)
    (hdvd : 3 ^ s ∣ 2 ^ E - 1) : 2 ≤ E := by
  have h3 : 3 ∣ 2 ^ E - 1 := by
    apply dvd_trans _ hdvd
    exact ⟨3 ^ (s - 1), by
      conv_lhs => rw [← Nat.sub_add_cancel hs]
      rw [pow_add, pow_one]
      ring⟩
  have heven := (three_dvd_two_pow_sub_one_iff hE).mp h3
  obtain ⟨m, hm⟩ := heven
  omega

/-- `s ≥ 2` forces at least six (hence at least four) trailing
evens. -/
theorem trailing_ge_six {E s : ℕ} (hE : 1 ≤ E) (hs : 2 ≤ s)
    (hdvd : 3 ^ s ∣ 2 ^ E - 1) : 6 ≤ E := by
  have h9 : 9 ∣ 2 ^ E - 1 := by
    apply dvd_trans _ hdvd
    exact ⟨3 ^ (s - 2), by
      have h1 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h1, ← pow_add]
      congr 1
      omega⟩
  have h6 := (nine_dvd_two_pow_sub_one_iff hE).mp h9
  obtain ⟨m, hm⟩ := h6
  omega

theorem trailing_ge_four {E s : ℕ} (hE : 1 ≤ E) (hs : 2 ≤ s)
    (hdvd : 3 ^ s ∣ 2 ^ E - 1) : 4 ≤ E :=
  le_trans (by norm_num) (trailing_ge_six hE hs hdvd)

#print axioms integralAt_iff_modEq
#print axioms integralAt_ball_iff
#print axioms trailing_ge_two
#print axioms trailing_ge_six

end CollatzConjecture.IntegralityDepthLTE
