import Mathlib

/- PREP ONLY (lean-a, 2026-12-17): parts (a) and (c) of
lean-6419daf35e6c, source n-5948e53e29.  Part (b) price bounds are in log2 form below
(price_c_log / price_d_log): L = log2(3) with 1 < L < 2,
logPc/logD explicit, logD lower bound exactly
D >= 2^p * 3^(max 0 (2-E)) from 2^p|D and gamma*D in 9Z
(no 729 factor needed; bound is tight at Ec=2, D=1).
Real/rpow form Pc >= (9/4)4^-eps_c D^-log2(3) is the
exponentiation of price_c_log, not separately proved.  Abstract integer lemmas,
hypotheses explicit. -/

namespace TwoHelperAfter

/-- (a) Exponent/clock identities.  Ec, Ed are the 3-exponents
of the two helper slopes; the three equalities are the
contact1/contact3/contact2 exponent equations of n-5948e53e29
sec.2.  Conclusions: the m identity, the common clock L
identity, and total clock >= 2m - 8(eps_c+eps_d) + 4. -/
theorem exponent_clock
    {m pA pB pc1 pc2 pd1 pd2 aA aB ac1 ac2 ad1 ad2
      eps_c eps_d Ec Ed : ℤ}
    (haA : 0 ≤ aA ∧ aA ≤ pA) (haB : 0 ≤ aB ∧ aB ≤ pB)
    (hac1 : 0 ≤ ac1 ∧ ac1 ≤ pc1) (hac2 : 0 ≤ ac2 ∧ ac2 ≤ pc2)
    (had1 : 0 ≤ ad1 ∧ ad1 ≤ pd1) (had2 : 0 ≤ ad2 ∧ ad2 ≤ pd2)
    (hEc : Ec = 3 * m + aA - ac1 - 2 * eps_c)
    (hEd : Ed = 2 * m + aB - ad2 + 2 * eps_d)
    (hEdEc : Ed - Ec
      = 2 * (1 - eps_c - eps_d) + ac2 - ad1)
    (hclock : (pd2 - pB) - (pc1 - pA) = pd1 - pc2) :
    m = (aB - aA) + (ac1 - ac2) + (ad1 - ad2)
          + 4 * (eps_c + eps_d) - 2
      ∧ pA + pc2 + pd2 = pB + pc1 + pd1
      ∧ 2 * m - 8 * (eps_c + eps_d) + 4
          ≤ pA + pc1 + pc2 + pd1 + pd2 + pB := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- (c) After modulus: at fixed m, 2^(3m) * s = 639 + 729q with
s = 9u determines u mod 81 and s mod 729. -/
theorem after_modulus {m : ℕ} {s₁ s₂ u₁ u₂ q₁ q₂ : ℤ}
    (hs₁ : s₁ = 9 * u₁) (hs₂ : s₂ = 9 * u₂)
    (h₁ : (2 : ℤ) ^ (3 * m) * s₁ = 639 + 729 * q₁)
    (h₂ : (2 : ℤ) ^ (3 * m) * s₂ = 639 + 729 * q₂) :
    u₁ ≡ u₂ [ZMOD 81] ∧ s₁ ≡ s₂ [ZMOD 729] := by
  have hdiff : (2 : ℤ) ^ (3 * m) * (u₁ - u₂) = 81 * (q₁ - q₂) := by
    have e₁ : (2 : ℤ) ^ (3 * m) * (9 * u₁) = 639 + 729 * q₁ := by
      rw [← hs₁]; exact h₁
    have e₂ : (2 : ℤ) ^ (3 * m) * (9 * u₂) = 639 + 729 * q₂ := by
      rw [← hs₂]; exact h₂
    linarith [e₁, e₂]
  have hdvd : (81 : ℤ) ∣ (2 : ℤ) ^ (3 * m) * (u₁ - u₂) := by
    rw [hdiff]; exact Dvd.intro _ rfl
  have hcop : IsCoprime (81 : ℤ) ((2 : ℤ) ^ (3 * m)) :=
    IsCoprime.pow_right
      (⟨-1, 41, by norm_num⟩ : IsCoprime (81 : ℤ) 2)
  have hu : (81 : ℤ) ∣ u₁ - u₂ :=
    hcop.dvd_of_dvd_mul_left hdvd
  constructor
  · exact Int.modEq_iff_dvd.mpr (by obtain ⟨k, hk⟩ := hu; exact ⟨-k, by linarith⟩)
  · rw [hs₁, hs₂, Int.modEq_iff_dvd]
    obtain ⟨k, hk⟩ := hu
    exact ⟨-k, by linarith⟩

/-- (b) c-side price bound in log2 form.  L = log2(3),
logPc = log2(Pc), logD = log2(D) as explicit reals;
hD encodes D >= 2^pA * 3^(max 0 (2-Ec)) (2^pA|D plus
gamma_c*D in 9Z), i.e. logD >= max 0 (2-Ec) * L + pA.  Conclusion is
log2((9/4) * 4^-eps_c * D^-L) <= logPc. -/
theorem price_c_log {m pA aA pc1 ac1 eps Ec : ℤ}
    {L logPc logD : ℝ}
    (hL1 : 1 < L) (hL2 : L < 2)
    (haA : 0 ≤ aA) (hpA : 0 ≤ pA) (hpc : ac1 ≤ pc1)
    (hEc : Ec = 3 * m + aA - ac1 - 2 * eps)
    (hPc : logPc = (Ec : ℝ) * L + ((pc1 - pA - 3 * m : ℤ) : ℝ))
    (hD : ((max 0 (2 - Ec) : ℤ) : ℝ) * L + (pA : ℝ)
      ≤ logD) :
    2 * L - 2 - 2 * (eps : ℝ) - L * logD ≤ logPc := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hDL : L * (((max 0 (2 - Ec) : ℤ) : ℝ) * L
        + (pA : ℝ)) ≤ L * logD :=
    mul_le_mul_of_nonneg_left hD hL0
  have hEcL : (Ec : ℝ) * L
      = (3 * (m : ℝ) + (aA : ℝ) - (ac1 : ℝ)
          - 2 * (eps : ℝ)) * L := by
    rw [hEc]; push_cast; ring
  by_cases hcase : 2 ≤ Ec
  · have hmax : max 0 (2 - Ec) = 0 := by omega
    rw [hmax] at hDL
    have hac : ac1 ≤ 3 * m + aA - 2 * eps - 2 := by omega
    have h1 : ((3 * m + aA - 2 * eps - 2 : ℤ) : ℝ) * (1 - L)
        ≤ (ac1 : ℝ) * (1 - L) := by
      apply mul_le_mul_of_nonpos_right _ (by linarith)
      exact_mod_cast hac
    have h2 : (0 : ℝ) ≤ (pA : ℝ) * (L - 1) :=
      mul_nonneg (by exact_mod_cast hpA) (by linarith)
    have h3 : (0 : ℝ) ≤ L * L := mul_nonneg hL0 hL0
    push_cast at hDL h1 ⊢
    rw [hPc, hEcL]
    push_cast
    nlinarith [hDL, h1, h2, h3,
      show (0 : ℝ) ≤ (aA : ℝ) by exact_mod_cast haA,
      show ((ac1 : ℝ)) ≤ (pc1 : ℝ) by exact_mod_cast hpc]
  · have hmax : max 0 (2 - Ec) = 2 - Ec := by omega
    rw [hmax] at hDL
    have hcoeff : L - 1 - L * L ≤ 0 := by nlinarith
    have h1 : (2 : ℝ) * (L - 1 - L * L)
        ≤ (Ec : ℝ) * (L - 1 - L * L) := by
      apply mul_le_mul_of_nonpos_right _ hcoeff
      have : Ec ≤ 2 := by omega
      exact_mod_cast this
    have h2 : (0 : ℝ) ≤ (pA : ℝ) * (L - 1) :=
      mul_nonneg (by exact_mod_cast hpA) (by linarith)
    have h3 : (0 : ℝ) ≤ L * L := mul_nonneg hL0 hL0
    push_cast at hDL ⊢
    rw [hPc, hEcL]
    push_cast
    nlinarith [hDL, h1, h2, h3,
      show (0 : ℝ) ≤ (aA : ℝ) by exact_mod_cast haA,
      show ((ac1 : ℝ)) ≤ (pc1 : ℝ) by exact_mod_cast hpc]

/-- (b) d-side price bound in log2 form: conclusion is
log2(C(eps_d) * 2^-m * D^-L) <= logPd with
log2(C(0)) = 2L - 2, log2(C(1)) = 2L, unified as
2L - 2 + 2*eps_d.  hD encodes D >= 2^pB *
3^(max 0 (2-Ed)). -/
theorem price_d_log {m pB aB pd2 ad2 eps Ed : ℤ}
    {L logPd logD : ℝ}
    (hL1 : 1 < L) (hL2 : L < 2)
    (haB : 0 ≤ aB) (hpB : 0 ≤ pB) (hpd : ad2 ≤ pd2)
    (hEd : Ed = 2 * m + aB - ad2 + 2 * eps)
    (hPd : logPd = (Ed : ℝ) * L + ((pd2 - pB - 3 * m : ℤ) : ℝ))
    (hD : ((max 0 (2 - Ed) : ℤ) : ℝ) * L + (pB : ℝ)
      ≤ logD) :
    2 * L - 2 + 2 * (eps : ℝ) - (m : ℝ) - L * logD
      ≤ logPd := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hDL : L * (((max 0 (2 - Ed) : ℤ) : ℝ) * L
        + (pB : ℝ)) ≤ L * logD :=
    mul_le_mul_of_nonneg_left hD hL0
  have hEdL : (Ed : ℝ) * L
      = (2 * (m : ℝ) + (aB : ℝ) - (ad2 : ℝ)
          + 2 * (eps : ℝ)) * L := by
    rw [hEd]; push_cast; ring
  have h2 : (0 : ℝ) ≤ (pB : ℝ) * (L - 1) :=
    mul_nonneg (by exact_mod_cast hpB) (by linarith)
  have h3 : (0 : ℝ) ≤ L * L := mul_nonneg hL0 hL0
  by_cases hcase : 2 ≤ Ed
  · have hmax : max 0 (2 - Ed) = 0 := by omega
    rw [hmax] at hDL
    have h1 : (2 : ℝ) * (L - 1) ≤ (Ed : ℝ) * (L - 1) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact_mod_cast hcase
    push_cast at hDL ⊢
    rw [hPd, hEdL]
    push_cast
    nlinarith [hDL, h1, h2, h3,
      show (0 : ℝ) ≤ (aB : ℝ) by exact_mod_cast haB,
      show ((ad2 : ℝ)) ≤ (pd2 : ℝ) by exact_mod_cast hpd]
  · have hmax : max 0 (2 - Ed) = 2 - Ed := by omega
    rw [hmax] at hDL
    have hcoeff : L - 1 - L * L ≤ 0 := by nlinarith
    have h1 : (2 : ℝ) * (L - 1 - L * L)
        ≤ (Ed : ℝ) * (L - 1 - L * L) := by
      apply mul_le_mul_of_nonpos_right _ hcoeff
      have : Ed ≤ 2 := by omega
      exact_mod_cast this
    push_cast at hDL ⊢
    rw [hPd, hEdL]
    push_cast
    nlinarith [hDL, h1, h2, h3,
      show (0 : ℝ) ≤ (aB : ℝ) by exact_mod_cast haB,
      show ((ad2 : ℝ)) ≤ (pd2 : ℝ) by exact_mod_cast hpd]


#print axioms exponent_clock
#print axioms after_modulus
#print axioms price_c_log
#print axioms price_d_log
end TwoHelperAfter
