import Mathlib

/-!
# Modulus coprimality across cycle shapes (fermat-descent §3.1)

For shapes `(S, K)` and `(S', K')` with `δ = |S·K' − S'·K|`,
`gcd(2^S − 3^K, 2^{S'} − 3^{K'})` divides `gcd(2^δ − 1, 3^δ − 1)`.
Corollary: when `δ = 1` (consecutive convergents of `log₂ 3`) the moduli are coprime.
-/

namespace CollatzConjecture.Ceiling.CycleModulusCoprime

/-- If `a^n ≡ a^m (mod g)`, `n ≤ m` and `g` is prime to `a`, then `g ∣ a^(m-n) - 1`. -/
theorem dvd_pow_sub_one_of_modEq {g a : ℤ} {m n : ℕ} (hnm : n ≤ m) (hg : IsCoprime g a)
    (h : a ^ n ≡ a ^ m [ZMOD g]) : g ∣ a ^ (m - n) - 1 := by
  have h1 : g ∣ a ^ m - a ^ n := (Int.modEq_iff_dvd.mp h)
  have h2 : a ^ m - a ^ n = a ^ n * (a ^ (m - n) - 1) := by
    have : a ^ m = a ^ n * a ^ (m - n) := by
      rw [← pow_add, Nat.add_sub_cancel' hnm]
    rw [this]; ring
  rw [h2] at h1
  exact (hg.pow_right).dvd_of_dvd_mul_left h1

/-- `2^S − 3^K` is odd once `S ≥ 1`. -/
theorem isCoprime_two {S K : ℕ} (hS : S ≠ 0) : IsCoprime ((2 : ℤ) ^ S - 3 ^ K) 2 := by
  refine (Int.prime_two.coprime_iff_not_dvd.mpr ?_).symm
  intro h
  have h2 : (2 : ℤ) ∣ 2 ^ S := dvd_pow_self 2 hS
  have h3 : (2 : ℤ) ∣ 3 ^ K := by
    have := dvd_sub h2 h
    simpa using this
  have := Int.prime_two.dvd_of_dvd_pow h3
  norm_num at this

/-- `2^S − 3^K` is prime to 3 once `K ≥ 1`. -/
theorem isCoprime_three {S K : ℕ} (hK : K ≠ 0) : IsCoprime ((2 : ℤ) ^ S - 3 ^ K) 3 := by
  refine (Int.prime_three.coprime_iff_not_dvd.mpr ?_).symm
  intro h
  have h3 : (3 : ℤ) ∣ 3 ^ K := dvd_pow_self 3 hK
  have h2 : (3 : ℤ) ∣ 2 ^ S := by
    have := dvd_add h h3
    simpa using this
  have := Int.prime_three.dvd_of_dvd_pow h2
  norm_num at this

/-- One-sided core: if `S'·K ≤ S·K'` then the gcd divides `a^(SK' − S'K) − 1` for
`a = 2` and `a = 3`, provided the gcd is prime to `a`. -/
theorem dvd_core {S K S' K' : ℕ} (hle : S' * K ≤ S * K') :
    let g : ℤ := (Int.gcd ((2 : ℤ) ^ S - 3 ^ K) ((2 : ℤ) ^ S' - 3 ^ K') : ℤ)
    (IsCoprime g 2 → g ∣ (2 : ℤ) ^ (S * K' - S' * K) - 1) ∧
    (IsCoprime g 3 → g ∣ (3 : ℤ) ^ (S * K' - S' * K) - 1) := by
  intro g
  have hA : g ∣ (2 : ℤ) ^ S - 3 ^ K := Int.gcd_dvd_left _ _
  have hB : g ∣ (2 : ℤ) ^ S' - 3 ^ K' := Int.gcd_dvd_right _ _
  have eA : (3 : ℤ) ^ K ≡ 2 ^ S [ZMOD g] := Int.modEq_iff_dvd.mpr hA
  have eB : (3 : ℤ) ^ K' ≡ 2 ^ S' [ZMOD g] := Int.modEq_iff_dvd.mpr hB
  have hle' : K * S' ≤ K' * S := by
    rw [mul_comm K, mul_comm K']; exact hle
  constructor
  · intro hc
    -- 2^{S'K} ≡ 3^{K'K} = 3^{KK'} ≡ 2^{SK'}
    have e1 : (2 : ℤ) ^ (S' * K) ≡ 3 ^ (K' * K) [ZMOD g] := by
      rw [pow_mul, pow_mul]; exact (eB.pow K).symm
    have e2 : (3 : ℤ) ^ (K * K') ≡ 2 ^ (S * K') [ZMOD g] := by
      rw [pow_mul, pow_mul]; exact eA.pow K'
    have e : (2 : ℤ) ^ (S' * K) ≡ 2 ^ (S * K') [ZMOD g] := by
      rw [mul_comm K' K] at e1; exact e1.trans e2
    exact dvd_pow_sub_one_of_modEq hle hc e
  · intro hc
    -- 3^{K S'} ≡ 2^{S K'}... done via 3^{KS'} ≡ 2^{SS'} ≡ 3^{K'S}
    have e1 : (3 : ℤ) ^ (K * S') ≡ 2 ^ (S * S') [ZMOD g] := by
      rw [pow_mul, pow_mul]; exact eA.pow S'
    have e2 : (2 : ℤ) ^ (S' * S) ≡ 3 ^ (K' * S) [ZMOD g] := by
      rw [pow_mul, pow_mul]; exact (eB.pow S).symm
    have e : (3 : ℤ) ^ (K * S') ≡ 3 ^ (K' * S) [ZMOD g] := by
      rw [mul_comm S S'] at e1; exact e1.trans e2
    have := dvd_pow_sub_one_of_modEq hle' hc e
    have hx : K' * S - K * S' = S * K' - S' * K := by
      rw [mul_comm K' S, mul_comm K S']
    rwa [hx] at this

/-- **Modulus coprimality lemma.** With `δ = |S·K' − S'·K|`,
`gcd(2^S − 3^K, 2^{S'} − 3^{K'})` divides `gcd(2^δ − 1, 3^δ − 1)`. -/
theorem gcd_dvd_gcd_pow_sub_one (S K S' K' : ℕ) :
    ((Int.gcd ((2 : ℤ) ^ S - 3 ^ K) ((2 : ℤ) ^ S' - 3 ^ K') : ℕ) : ℤ) ∣
      ((Int.gcd ((2 : ℤ) ^ ((S * K' : ℤ) - S' * K).natAbs - 1)
        ((3 : ℤ) ^ ((S * K' : ℤ) - S' * K).natAbs - 1) : ℕ) : ℤ) := by
  set δ := ((S * K' : ℤ) - S' * K).natAbs with hδ
  by_cases h0 : δ = 0
  · rw [h0]; simp
  set g : ℤ := (Int.gcd ((2 : ℤ) ^ S - 3 ^ K) ((2 : ℤ) ^ S' - 3 ^ K') : ℤ) with hg
  have hA : g ∣ (2 : ℤ) ^ S - 3 ^ K := Int.gcd_dvd_left _ _
  have hB : g ∣ (2 : ℤ) ^ S' - 3 ^ K' := Int.gcd_dvd_right _ _
  -- g is prime to 2 and to 3 (δ ≠ 0 rules out S = S' = 0 and K = K' = 0)
  have c2 : IsCoprime g 2 := by
    by_cases hS : S = 0
    · have hS' : S' ≠ 0 := by
        rintro rfl; apply h0; simp [hδ, hS]
      exact (isCoprime_two (K := K') hS').of_isCoprime_of_dvd_left hB
    · exact (isCoprime_two (K := K) hS).of_isCoprime_of_dvd_left hA
  have c3 : IsCoprime g 3 := by
    by_cases hK : K = 0
    · have hK' : K' ≠ 0 := by
        rintro rfl; apply h0; simp [hδ, hK]
      exact (isCoprime_three (S := S') hK').of_isCoprime_of_dvd_left hB
    · exact (isCoprime_three (S := S) hK).of_isCoprime_of_dvd_left hA
  rcases le_total (S' * K) (S * K') with hle | hle
  · have hd : δ = S * K' - S' * K := by
      rw [hδ]; omega
    obtain ⟨d2, d3⟩ := dvd_core (S := S) (K := K) (S' := S') (K' := K') hle
    rw [hd]
    exact Int.dvd_coe_gcd (d2 c2) (d3 c3)
  · have hd : δ = S' * K - S * K' := by
      rw [hδ]; omega
    obtain ⟨d2, d3⟩ := dvd_core (S := S') (K := K') (S' := S) (K' := K) hle
    have hgc : g = (Int.gcd ((2 : ℤ) ^ S' - 3 ^ K') ((2 : ℤ) ^ S - 3 ^ K) : ℤ) := by
      rw [hg, Int.gcd_comm]
    rw [hgc] at c2 c3
    rw [hd, hgc]
    exact Int.dvd_coe_gcd (d2 c2) (d3 c3)

/-- **Convergent corollary.** If `|S·K' − S'·K| = 1` (e.g. consecutive continued-fraction
convergents of `log₂ 3`), then `2^S − 3^K` and `2^{S'} − 3^{K'}` are coprime. -/
theorem gcd_eq_one_of_det_one {S K S' K' : ℕ} (h : ((S * K' : ℤ) - S' * K).natAbs = 1) :
    Int.gcd ((2 : ℤ) ^ S - 3 ^ K) ((2 : ℤ) ^ S' - 3 ^ K') = 1 := by
  have := gcd_dvd_gcd_pow_sub_one S K S' K'
  rw [h] at this
  norm_num at this
  exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this

end CollatzConjecture.Ceiling.CycleModulusCoprime
