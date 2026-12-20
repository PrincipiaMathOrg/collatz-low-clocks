import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxRecDepth 100000

/-!
Donor forcing lemma (tcejvan19): residue modulus `3^(v-2)` in `s = 81 * u`.

For a donor `D = (2^p * N + uD) / 3^v` with `N = 2^(770 + 4374 * u)`
(so the numerator is `2^(770 + p + 4374 * u) + uD`):

* `donor_iff_congruence`: given integrality `3^v * D = 2^(770+p+4374u) + uD`,
  `D ≡ 1 [MOD 9]` iff `2^(770+p+4374u) + uD ≡ 3^v [MOD 3^(v+2)]`.
  So `D ≡ 1 (mod 9)` costs exactly two ternary digits beyond integrality.
* `three_pow_eight_dvd` / `not_three_pow_nine_dvd`: `v3(2^4374 - 1) = 8`.
* `compatibility_mod_three_pow_eight`: for `v ≥ 6` the congruence forces
  the single compatibility `2^(770+p) + uD ≡ 3^v [MOD 3^8]`, independent
  of `u`.
* `unique_mod`: for `v ≥ 7`, two solutions `u₁, u₂` (same `p, uD, v`)
  satisfy `u₁ ≡ u₂ [MOD 3^(v-6)]`, hence `81u₁ ≡ 81u₂ [MOD 3^(v-2)]`.
  The key step is LTE: `3^(8+k) ∣ (2^4374)^d - 1 → 3^k ∣ d`
  (`pow_dvd_of_pow_dvd`).
* `periodic`: shifting a solution by `3^(v-6)` gives another solution.
  Together: given one solution, the solution set in `u` is exactly one
  residue class modulo `3^(v-6)` — density `3^(6-v)` — and in `s = 81u`
  exactly one class modulo `3^(v-2)`.
* `independent_of_u_of_le_six`: for `v ≤ 6` the congruence, hence
  donorhood, is independent of `u`.

This is verification/formalization of tcejvan19's lemma, not a new
mechanism.  It caps single-donor purchases on the `s ≡ 0 (mod 81)`
height-three family (a coarse class `u mod 3^k` can contain a donor
only in the forced class above; e.g. `s mod 3^21` forces `v = 23` at
the boundary, `s mod 3^19` forces `v = 21`).  It does not exhibit a
donor at any actual buyer, does not prove the chain class modulus for
several donors, and discharges neither row-314 callback.
-/

namespace DonorForcing

/-- The donor congruence: numerator `≡ 3^v (mod 3^(v+2))`. -/
def DonorCongruence (p u v uD : ℕ) : Prop :=
  2 ^ (770 + p + 4374 * u) + uD ≡ 3 ^ v [MOD 3 ^ (v + 2)]

/-- Integrality plus `D ≡ 1 (mod 9)` is exactly the donor congruence.
The `D ≡ 1 (mod 9)` condition costs two ternary digits beyond
integrality: modulus `3^(v+2)`, not `3^v`. -/
theorem donor_iff_congruence {p u v uD D : ℕ}
    (hD : 3 ^ v * D = 2 ^ (770 + p + 4374 * u) + uD) :
    D ≡ 1 [MOD 9] ↔ DonorCongruence p u v uD := by
  have hmod : 3 ^ v * 9 = 3 ^ (v + 2) := by ring
  constructor
  · intro h1
    have h : 3 ^ v * D ≡ 3 ^ v * 1 [MOD 3 ^ v * 9] :=
      Nat.ModEq.mul_left' (3 ^ v) h1
    rw [hD, hmod, mul_one] at h
    exact h
  · intro h
    have h' : 3 ^ v * D ≡ 3 ^ v * 1 [MOD 3 ^ v * 9] := by
      rw [hD, hmod, mul_one]
      exact h
    exact Nat.ModEq.mul_left_cancel' (pow_ne_zero v (by norm_num)) h'

/-- `3^8 ∣ 2^4374 - 1`. -/
theorem three_pow_eight_dvd : 3 ^ 8 ∣ 2 ^ 4374 - 1 :=
  Nat.modEq_zero_iff_dvd.mp (by decide +kernel)

/-- `3^9 ∤ 2^4374 - 1`, so `v3(2^4374 - 1) = 8` exactly. -/
theorem not_three_pow_nine_dvd : ¬ 3 ^ 9 ∣ 2 ^ 4374 - 1 := by
  rw [← Nat.modEq_zero_iff_dvd]
  decide +kernel

theorem three_dvd_sub_one : 3 ∣ 2 ^ 4374 - 1 :=
  dvd_trans (by norm_num) three_pow_eight_dvd

theorem not_three_dvd_two_pow : ¬ 3 ∣ 2 ^ 4374 := by
  intro h3
  have hprime : Nat.Prime 3 := Nat.prime_three
  have := hprime.dvd_of_dvd_pow h3
  norm_num at this

/-- LTE key step: `3^(8+k) ∣ (2^4374)^d - 1` forces `3^k ∣ d`.
Uses `v3(2^4374 - 1) = 8` and lifting the exponent at `p = 3`. -/
theorem pow_dvd_of_pow_dvd {k d : ℕ}
    (h : 3 ^ (8 + k) ∣ (2 ^ 4374) ^ d - 1) : 3 ^ k ∣ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hle : ((8 + k : ℕ) : ℕ∞) ≤ emultiplicity 3 ((2 ^ 4374) ^ d - 1) :=
    le_emultiplicity_of_pow_dvd h
  have hLTE : emultiplicity 3 ((2 ^ 4374) ^ d - 1 ^ d)
      = emultiplicity 3 (2 ^ 4374 - 1) + emultiplicity 3 d :=
    Nat.emultiplicity_pow_sub_pow Nat.prime_three (by decide)
      three_dvd_sub_one not_three_dvd_two_pow d
  rw [one_pow] at hLTE
  have hlt : emultiplicity 3 (2 ^ 4374 - 1) < 9 :=
    emultiplicity_lt_iff_not_dvd.mpr not_three_pow_nine_dvd
  rw [hLTE] at hle
  have h8 : emultiplicity 3 (2 ^ 4374 - 1) ≤ 8 := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_lt (lt_trans hlt (WithTop.coe_lt_top 9)))
    rw [← hn] at hlt ⊢
    norm_cast at hlt ⊢
    omega
  have hk : (k : ℕ∞) ≤ emultiplicity 3 d := by
    by_cases htop : emultiplicity 3 d = ⊤
    · rw [htop]; exact le_top
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (by norm_num) h8)
    rw [← hm, ← hn] at hle
    rw [← hn] at h8
    rw [← hm]
    have hle' : 8 + k ≤ n + m := by exact_mod_cast hle
    have h8' : n ≤ 8 := by exact_mod_cast h8
    exact_mod_cast (by omega : k ≤ m)
  exact pow_dvd_of_le_emultiplicity hk

/-- Periodicity core: `(2^4374)^(3^(v-6)) ≡ 1 [MOD 3^(v+2)]` for `v ≥ 6`,
by LTE (`v3` of the left side minus one is at least `8 + (v - 6)`). -/
theorem pow_period_modEq {v : ℕ} (hv : 6 ≤ v) :
    (2 ^ 4374) ^ (3 ^ (v - 6)) ≡ 1 [MOD 3 ^ (v + 2)] := by
  apply Nat.ModEq.symm
  apply Nat.modEq_of_dvd' (Nat.one_le_pow _ _ (by norm_num))
  apply pow_dvd_of_le_emultiplicity
  have hLTE : emultiplicity 3 ((2 ^ 4374) ^ (3 ^ (v - 6)) - 1 ^ (3 ^ (v - 6)))
      = emultiplicity 3 (2 ^ 4374 - 1) + emultiplicity 3 (3 ^ (v - 6)) :=
    Nat.emultiplicity_pow_sub_pow Nat.prime_three (by decide)
      three_dvd_sub_one not_three_dvd_two_pow _
  rw [one_pow] at hLTE
  rw [hLTE]
  have h1 : ((8 : ℕ) : ℕ∞) ≤ emultiplicity 3 (2 ^ 4374 - 1) :=
    le_emultiplicity_of_pow_dvd three_pow_eight_dvd
  have h2 : ((v - 6 : ℕ) : ℕ∞) ≤ emultiplicity 3 (3 ^ (v - 6)) :=
    le_emultiplicity_of_pow_dvd (dvd_refl _)
  have hv' : v + 2 = 8 + (v - 6) := by omega
  rw [hv']
  push_cast
  exact add_le_add h1 h2

/-- Numerator factorization: `2^(770+p+4374u) = 2^(770+p) * (2^4374)^u`. -/
theorem numerator_factor (p u : ℕ) :
    2 ^ (770 + p + 4374 * u) = 2 ^ (770 + p) * (2 ^ 4374) ^ u := by
  rw [pow_add, pow_mul]

/-- Compatibility: for `v ≥ 6`, a donor congruence forces the single
`u`-independent compatibility `2^(770+p) + uD ≡ 3^v [MOD 3^8]`. -/
theorem compatibility_mod_three_pow_eight {p u v uD : ℕ} (hv : 6 ≤ v)
    (h : DonorCongruence p u v uD) :
    2 ^ (770 + p) + uD ≡ 3 ^ v [MOD 3 ^ 8] := by
  have h8 : 2 ^ (770 + p + 4374 * u) + uD ≡ 3 ^ v [MOD 3 ^ 8] :=
    h.of_dvd (pow_dvd_pow 3 (by omega))
  have hA : (2 ^ 4374) ^ u ≡ 1 [MOD 3 ^ 8] := by
    have h1 : 2 ^ 4374 ≡ 1 [MOD 3 ^ 8] :=
      (Nat.modEq_of_dvd' (pow_pos (by norm_num : (0 : ℕ) < 2) 4374) three_pow_eight_dvd).symm
    calc (2 ^ 4374) ^ u ≡ 1 ^ u [MOD 3 ^ 8] := h1.pow u
      _ = 1 := one_pow u
  have hnum : 2 ^ (770 + p + 4374 * u) ≡ 2 ^ (770 + p) [MOD 3 ^ 8] := by
    rw [numerator_factor]
    calc 2 ^ (770 + p) * (2 ^ 4374) ^ u
        ≡ 2 ^ (770 + p) * 1 [MOD 3 ^ 8] := hA.mul_left (2 ^ (770 + p))
      _ = 2 ^ (770 + p) := mul_one _
  exact (hnum.add_right uD).symm.trans h8

/-- Uniqueness: for `v ≥ 7`, two donor congruences with the same
`p, uD, v` force `u₁ ≡ u₂ [MOD 3^(v-6)]`. -/
theorem unique_mod {p u₁ u₂ v uD : ℕ} (hv : 7 ≤ v)
    (h₁ : DonorCongruence p u₁ v uD) (h₂ : DonorCongruence p u₂ v uD) :
    u₁ ≡ u₂ [MOD 3 ^ (v - 6)] := by
  -- Cancel the common unit `2^(770+p)` and the additive `uD`.
  have hcancel : (2 ^ 4374) ^ u₁ ≡ (2 ^ 4374) ^ u₂ [MOD 3 ^ (v + 2)] := by
    have heq : 2 ^ (770 + p) * (2 ^ 4374) ^ u₁ + uD
        ≡ 2 ^ (770 + p) * (2 ^ 4374) ^ u₂ + uD [MOD 3 ^ (v + 2)] := by
      have e₁ : 2 ^ (770 + p) * (2 ^ 4374) ^ u₁ + uD
          = 2 ^ (770 + p + 4374 * u₁) + uD := by rw [numerator_factor]
      have e₂ : 2 ^ (770 + p) * (2 ^ 4374) ^ u₂ + uD
          = 2 ^ (770 + p + 4374 * u₂) + uD := by rw [numerator_factor]
      rw [e₁, e₂]
      exact h₁.trans h₂.symm
    have hmul : 2 ^ (770 + p) * (2 ^ 4374) ^ u₁
        ≡ 2 ^ (770 + p) * (2 ^ 4374) ^ u₂ [MOD 3 ^ (v + 2)] :=
      Nat.ModEq.add_right_cancel' uD heq
    apply Nat.ModEq.cancel_left_of_coprime _ hmul
    exact (Nat.coprime_pow_left_iff (by omega : 0 < v + 2) 3 _).mpr
      ((Nat.coprime_pow_right_iff (by omega : 0 < 770 + p) 3 2).mpr (by decide))
  -- Reduce to `3^(v+2) ∣ (2^4374)^d - 1` for `d = |u₂ - u₁|`, then LTE.
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂ with H
  · exact (H h₂ h₁ hcancel.symm (le_of_not_ge hle)).symm
  obtain ⟨d, rfl⟩ : ∃ d, u₂ = u₁ + d := ⟨u₂ - u₁, by omega⟩
  rw [Nat.modEq_iff_dvd' hle]
  have hdvd : 3 ^ (v + 2) ∣ (2 ^ 4374) ^ d - 1 := by
    have hpow : (2 ^ 4374) ^ (u₁ + d) = (2 ^ 4374) ^ u₁ * (2 ^ 4374) ^ d :=
      pow_add _ _ _
    rw [hpow] at hcancel
    have h1 : (2 ^ 4374) ^ u₁ * 1
        ≡ (2 ^ 4374) ^ u₁ * (2 ^ 4374) ^ d [MOD 3 ^ (v + 2)] := by
      rw [mul_one]
      exact hcancel
    have hunit : (1 : ℕ) ≡ (2 ^ 4374) ^ d [MOD 3 ^ (v + 2)] := by
      apply Nat.ModEq.cancel_left_of_coprime _ h1
      exact (Nat.coprime_pow_left_iff (by omega : 0 < v + 2) 3 _).mpr
        (Nat.Coprime.pow_right u₁
          ((Nat.coprime_pow_right_iff (by norm_num : 0 < 4374) 3 2).mpr (by decide)))
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp hunit
  have hv' : v + 2 = 8 + (v - 6) := by omega
  rw [hv'] at hdvd
  have := pow_dvd_of_pow_dvd hdvd
  simpa using this

/-- Uniqueness in `s = 81u`: `s₁ ≡ s₂ [MOD 3^(v-2)]`. -/
theorem unique_mod_s {p u₁ u₂ v uD : ℕ} (hv : 7 ≤ v)
    (h₁ : DonorCongruence p u₁ v uD) (h₂ : DonorCongruence p u₂ v uD) :
    81 * u₁ ≡ 81 * u₂ [MOD 3 ^ (v - 2)] := by
  have h := Nat.ModEq.mul_left' 81 (unique_mod hv h₁ h₂)
  have hmod : 81 * 3 ^ (v - 6) = 3 ^ (v - 2) := by
    have : v - 2 = 4 + (v - 6) := by omega
    rw [this, pow_add]
    norm_num
  rwa [hmod] at h

/-- Periodicity: shifting a solution `u` by `3^(v-6)` gives a solution. -/
theorem periodic {p u v uD : ℕ} (hv : 6 ≤ v)
    (h : DonorCongruence p u v uD) :
    DonorCongruence p (u + 3 ^ (v - 6)) v uD := by
  unfold DonorCongruence at h ⊢
  have hnum : 2 ^ (770 + p + 4374 * (u + 3 ^ (v - 6)))
      ≡ 2 ^ (770 + p + 4374 * u) [MOD 3 ^ (v + 2)] := by
    have e1 := numerator_factor p (u + 3 ^ (v - 6))
    have e2 := numerator_factor p u
    rw [e1, e2, pow_add (2 ^ 4374) u (3 ^ (v - 6))]
    calc 2 ^ (770 + p) * ((2 ^ 4374) ^ u * (2 ^ 4374) ^ (3 ^ (v - 6)))
        ≡ 2 ^ (770 + p) * ((2 ^ 4374) ^ u * 1) [MOD 3 ^ (v + 2)] :=
          ((pow_period_modEq hv).mul_left ((2 ^ 4374) ^ u)).mul_left (2 ^ (770 + p))
      _ = 2 ^ (770 + p) * (2 ^ 4374) ^ u := by rw [mul_one]
  exact (hnum.add_right uD).trans h

/-- For `v ≤ 6` the donor congruence is independent of `u`:
`(2^4374)^u ≡ 1 [MOD 3^(v+2)]` since `v + 2 ≤ 8`. -/
theorem independent_of_u_of_le_six {p u₁ u₂ v uD : ℕ} (hv : v ≤ 6) :
    DonorCongruence p u₁ v uD ↔ DonorCongruence p u₂ v uD := by
  have hA : ∀ u : ℕ, (2 ^ 4374) ^ u ≡ 1 [MOD 3 ^ (v + 2)] := by
    intro u
    have h1 : 2 ^ 4374 ≡ 1 [MOD 3 ^ (v + 2)] := by
      have h8 : 2 ^ 4374 ≡ 1 [MOD 3 ^ 8] :=
        (Nat.modEq_of_dvd' (pow_pos (by norm_num : (0 : ℕ) < 2) 4374) three_pow_eight_dvd).symm
      exact h8.of_dvd (pow_dvd_pow 3 (by omega))
    calc (2 ^ 4374) ^ u ≡ 1 ^ u [MOD 3 ^ (v + 2)] := h1.pow u
      _ = 1 := one_pow u
  have hnum : ∀ u : ℕ,
      2 ^ (770 + p + 4374 * u) ≡ 2 ^ (770 + p) [MOD 3 ^ (v + 2)] := by
    intro u
    rw [numerator_factor]
    calc 2 ^ (770 + p) * (2 ^ 4374) ^ u
        ≡ 2 ^ (770 + p) * 1 [MOD 3 ^ (v + 2)] := (hA u).mul_left (2 ^ (770 + p))
      _ = 2 ^ (770 + p) := mul_one _
  unfold DonorCongruence
  constructor <;> intro h
  · exact ((hnum u₂).add_right uD).trans
      (((hnum u₁).add_right uD).symm.trans h)
  · exact ((hnum u₁).add_right uD).trans
      (((hnum u₂).add_right uD).symm.trans h)

#print axioms donor_iff_congruence
#print axioms pow_dvd_of_pow_dvd
#print axioms unique_mod
#print axioms periodic
#print axioms independent_of_u_of_le_six

end DonorForcing
