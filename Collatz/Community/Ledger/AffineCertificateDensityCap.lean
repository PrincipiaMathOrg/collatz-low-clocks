import Mathlib

set_option maxRecDepth 8192

namespace CollatzConjecture.AffineCertificateDensityCap

open Finset

/-- Exact exponential comparison behind the density cap, proved by
factoring into small powers: `10^10 < 3^21` and `10^4 < 3^13`. -/
theorem ten_pow_lt_three_pow_307 : (10 : ℕ) ^ 144 < 3 ^ 307 := by
  have h1 : (10 : ℕ) ^ 10 < 3 ^ 21 := by norm_num
  have h2 : (10 : ℕ) ^ 4 < 3 ^ 13 := by norm_num
  have h3 : (10 : ℕ) ^ 140 < 3 ^ 294 := by
    calc (10 : ℕ) ^ 140 = (10 ^ 10) ^ 14 := by rw [← pow_mul]
      _ < (3 ^ 21) ^ 14 :=
          pow_lt_pow_left₀ h1 (Nat.zero_le _) (by norm_num : 14 ≠ 0)
      _ = 3 ^ 294 := by rw [← pow_mul]
  have h4 : (10 : ℕ) ^ 144 < 3 ^ 294 * 3 ^ 13 := by
    have h144 : (10 : ℕ) ^ 144 = 10 ^ 140 * 10 ^ 4 := by
      rw [← pow_add]
    rw [h144]
    exact mul_lt_mul'' h3 h2 (Nat.zero_le _) (Nat.zero_le _)
  rwa [← pow_add] at h4

theorem ten_pow_lt_three_pow : (10 : ℕ) ^ 144 < 3 ^ 557 :=
  lt_trans ten_pow_lt_three_pow_307
    (pow_lt_pow_right₀ (by norm_num) (by norm_num))

/-- A single residue class modulo `3^557` has density below `10^-144`. -/
theorem class_density_lt :
    (1 : ℝ) / 3 ^ 557 < 1 / 10 ^ 144 := by
  apply one_div_lt_one_div_of_lt
  · exact pow_pos (by norm_num) _
  · exact_mod_cast ten_pow_lt_three_pow

/-- For odd-count parameter `o ≥ 562`, a class modulo `3^(o-5)` is at
least as thin as a class modulo `3^557`, hence also below `10^-144`. -/
theorem deep_class_density_lt {o : ℕ} (ho : 562 ≤ o) :
    (1 : ℝ) / 3 ^ (o - 5) < 1 / 10 ^ 144 := by
  have hle : (1 : ℝ) / 3 ^ (o - 5) ≤ 1 / 3 ^ 557 := by
    apply one_div_le_one_div_of_le
    · exact pow_pos (by norm_num) _
    · apply pow_le_pow_right₀ (by norm_num)
      omega
  exact lt_of_le_of_lt hle class_density_lt

/-- Union-bound form: if the union density is at most the sum of the
certificate densities, each certificate has density at most `3^-557`,
and there are at most `3^250` certificates, then the union density is
below `10^-144`. The union bound and certificate count are explicit
hypotheses; the tilt-sum estimate producing them is not asserted here. -/
theorem union_density_cap {ι : Type*} (I : Finset ι) (d : ι → ℝ)
    (unionDensity : ℝ)
    (hunion : unionDensity ≤ ∑ i ∈ I, d i)
    (hd : ∀ i ∈ I, d i ≤ 1 / 3 ^ 557)
    (hcard : I.card ≤ 3 ^ 250) :
    unionDensity < 1 / 10 ^ 144 := by
  have hsum : ∑ i ∈ I, d i ≤ (I.card : ℝ) * (1 / 3 ^ 557) := by
    calc ∑ i ∈ I, d i ≤ ∑ _i ∈ I, (1 / 3 ^ 557 : ℝ) :=
          Finset.sum_le_sum hd
      _ = (I.card : ℝ) * (1 / 3 ^ 557) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcardR : (I.card : ℝ) ≤ 3 ^ 250 := by exact_mod_cast hcard
  have hprod : (I.card : ℝ) * (1 / 3 ^ 557) ≤ 1 / 3 ^ 307 := by
    have hpos : (0 : ℝ) ≤ 1 / 3 ^ 557 := by exact div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
    calc (I.card : ℝ) * (1 / 3 ^ 557)
        ≤ (3 ^ 250 : ℝ) * (1 / 3 ^ 557) :=
          mul_le_mul_of_nonneg_right hcardR hpos
      _ = 1 / 3 ^ 307 := by
          have hpow : (3 : ℝ) ^ 557 = 3 ^ 250 * 3 ^ 307 := by
            rw [← pow_add]
          rw [hpow]
          field_simp
  have hcap : (1 : ℝ) / 3 ^ 307 < 1 / 10 ^ 144 := by
    apply one_div_lt_one_div_of_lt
    · exact pow_pos (by norm_num) _
    · exact_mod_cast ten_pow_lt_three_pow_307
  exact lt_of_le_of_lt (le_trans hunion (le_trans hsum hprod)) hcap

/-- Successor residue obstruction: the two stated residues modulo
`3^13 = 1594323` are distinct, so the successor value cannot equal the
gate value. Residue inputs are explicit hypotheses. -/
theorem successor_residue_ne {hD gate : ℕ}
    (hh : hD % 3 ^ 13 = 987106)
    (hg : gate % 3 ^ 13 = 663932) :
    hD ≠ gate := by
  intro h
  rw [h, hg] at hh
  norm_num at hh

/-- The exact modulus and residue separation. -/
theorem residue_separation :
    3 ^ 13 = 1594323 ∧ 987106 - 663932 = 323174 := by
  norm_num

/-- Valuation-zero input in elementary form: if `3 ∤ U`, then `U` cannot
lie in any class all of whose members are divisible by `3`. -/
theorem not_three_dvd_of_valuation_zero {U : ℕ} (hU : ¬ 3 ∣ U) :
    ∀ m : ℕ, U ≠ 3 * m := by
  intro m h
  apply hU
  rw [h]
  exact Dvd.intro m rfl

end CollatzConjecture.AffineCertificateDensityCap
