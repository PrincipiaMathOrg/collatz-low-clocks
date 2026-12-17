import Collatz.Community.Ledger.Row314FootCore

namespace CollatzConjecture.Row314InteriorTariffExclusion

open ThreeHeightSixGateCertificates
open Row314FootRank (price low high factor Foot)
open private LowForm from Collatz.Community.Ledger.Row314FootCore

set_option exponentiation.threshold 2048

/-- If `g` divides both `s` and `m`, `m / g` is a power of two, and `2 * g`
does not divide `s`, then `Nat.gcd s m = g`. -/
private theorem gcd_eq_of_pow_two {g s m t : ℕ} (hg : 0 < g)
    (hgs : g ∣ s) (hm : m = g * 2 ^ t) (h2 : ¬ (2 * g) ∣ s) :
    Nat.gcd s m = g := by
  have hgm : g ∣ m := hm ▸ Dvd.intro _ rfl
  obtain ⟨k, hk⟩ := Nat.dvd_gcd hgs hgm
  have hk_dvd : k ∣ 2 ^ t := by
    have h := Nat.gcd_dvd_right s m
    rw [hk, hm] at h
    exact (Nat.mul_dvd_mul_iff_left hg).mp h
  by_cases h2k : 2 ∣ k
  · exfalso
    apply h2
    have hdvd : (2 * g) ∣ Nat.gcd s m := by
      rw [hk]
      obtain ⟨u, hu⟩ := h2k
      exact ⟨u, by rw [hu]; ring⟩
    exact hdvd.trans (Nat.gcd_dvd_left s m)
  · have hcop : Nat.Coprime k 2 := by
      have hle : Nat.gcd k 2 ≤ 2 :=
        Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right k 2)
      have hpos : 0 < Nat.gcd k 2 := Nat.gcd_pos_of_pos_right k (by norm_num)
      have hne : Nat.gcd k 2 ≠ 2 :=
        fun h => h2k (h ▸ Nat.gcd_dvd_left k 2)
      show Nat.gcd k 2 = 1
      omega
    have hk1 : k = 1 := (hcop.pow_right t).eq_one_of_dvd hk_dvd
    rw [hk, hk1, mul_one]

/-- An `Avoids` clause fails when the gcd is exactly `g` and the constant
agrees with the forbidden residue modulo `g`. -/
private theorem not_avoids_of_gcd {c s m r g : ℕ}
    (hgcd : Nat.gcd s m = g) (hres : c % g = r % g) :
    ¬ Avoids c s m r := by
  unfold Avoids
  rw [hgcd]
  exact fun h => h hres

/-- Price `1` excludes the own-one residue `82` modulo `576`: every other
branch of `price` is at least `2 ^ 30` or a multiple of `2 ^ 640`. -/
private theorem mod576_ne_of_price_eq_one {G : ℕ → ℕ} {b : ℕ}
    (h : price G b = 1) : b % 576 ≠ 82 := by
  intro hb
  have h946 : b % 4608 ≠ 946 := by omega
  unfold price at h
  simp only [h946, hb, ite_true, ite_false] at h
  split at h
  · -- Raised branch: high * _ = 1
    have hdvd : high ∣ 1 := ⟨_, h.symm⟩
    have := Nat.le_of_dvd (by norm_num) hdvd
    unfold high at this
    norm_num at this
  · split at h
    · -- Foot branch: low = 1
      unfold low at h
      norm_num at h
    · -- factor branch
      have hge : 2 ≤ factor (G (Row314FootRank.idx b)) := by
        unfold factor
        exact Nat.one_lt_two_pow_iff.mpr (by omega)
      omega

/-- Core exclusion: an Interior-shaped form (constant `82` mod `288`, slope
`0` mod `288`, `LowForm`, avoiding `946` mod `4608`) whose values all avoid
`82` mod `576` has slope divisible by `512`. Only the `LowForm` clauses at
`2304`, `4608`, `9437184` and the `4608 / 946` clause are used, via the
exact gcds `576`, `1152`, `2304` in the cases `v2(slope) = 6, 7, 8`. -/
theorem slope_dvd_512 {f : Form}
    (hc : f.constant % 288 = 82) (hs : f.slope % 288 = 0)
    (hlow : LowForm f)
    (helig : Avoids f.constant f.slope 4608 946)
    (h576 : ∀ n, value f n % 576 ≠ 82) :
    512 ∣ f.slope := by
  obtain ⟨hlow2304, hlow4608, -, hlowbig⟩ := hlow
  -- Constant is 370 mod 576 and slope is 0 mod 576.
  have hc576 : f.constant % 576 = 370 := by
    have h0 := h576 0
    unfold value at h0
    simp at h0
    omega
  have hs576 : f.slope % 576 = 0 := by
    by_contra hne
    have h1 := h576 1
    unfold value at h1
    simp at h1
    omega
  have h576dvd : 576 ∣ f.slope := Nat.dvd_of_mod_eq_zero hs576
  by_contra h512
  by_cases h128 : 128 ∣ f.slope
  · by_cases h256 : 256 ∣ f.slope
    · -- v2 = 8: 2304 ∣ slope, ¬4608 ∣ slope; four residue classes mod 2304.
      have h2304 : 2304 ∣ f.slope := by
        obtain ⟨u, hu⟩ := h576dvd
        obtain ⟨v, hv⟩ := h256
        refine ⟨u / 4, ?_⟩
        have : 4 ∣ u := by omega
        omega
      have h4608 : ¬ (2 * 2304) ∣ f.slope := by
        intro hd
        apply h512
        obtain ⟨u, hu⟩ := hd
        exact ⟨9 * u, by omega⟩
      have hcases : f.constant % 2304 = 370 ∨ f.constant % 2304 = 946 ∨
          f.constant % 2304 = 1522 ∨ f.constant % 2304 = 2098 := by omega
      rcases hcases with h | h | h | h
      · exact not_avoids_of_gcd
          (gcd_eq_of_pow_two (t := 1) (by norm_num) h2304 (by norm_num) h4608)
          (by omega) hlow4608
      · exact not_avoids_of_gcd
          (gcd_eq_of_pow_two (t := 1) (by norm_num) h2304 (by norm_num) h4608)
          (by omega) helig
      · exact not_avoids_of_gcd
          (gcd_eq_of_pow_two (t := 0) (by norm_num) h2304 (by norm_num) h4608)
          (by omega) hlow2304
      · exact not_avoids_of_gcd
          (gcd_eq_of_pow_two (t := 12) (by norm_num) h2304 (by norm_num) h4608)
          (by omega) hlowbig
    · -- v2 = 7: 1152 ∣ slope, ¬2304 ∣ slope; two residue classes mod 1152.
      have h1152 : 1152 ∣ f.slope := by
        obtain ⟨u, hu⟩ := h576dvd
        obtain ⟨v, hv⟩ := h128
        refine ⟨u / 2, ?_⟩
        have : 2 ∣ u := by omega
        omega
      have h2304 : ¬ (2 * 1152) ∣ f.slope := by
        intro hd
        apply h256
        obtain ⟨u, hu⟩ := hd
        exact ⟨9 * u, by omega⟩
      have hcases : f.constant % 1152 = 370 ∨ f.constant % 1152 = 946 := by
        omega
      rcases hcases with h | h
      · exact not_avoids_of_gcd
          (gcd_eq_of_pow_two (t := 2) (by norm_num) h1152 (by norm_num) h2304)
          (by omega) hlow4608
      · exact not_avoids_of_gcd
          (gcd_eq_of_pow_two (t := 2) (by norm_num) h1152 (by norm_num) h2304)
          (by omega) helig
  · -- v2 = 6: gcd(slope, 4608) = 576 and constant ≡ 370 (mod 576).
    have h1152 : ¬ (2 * 576) ∣ f.slope := by
      intro hd
      apply h128
      obtain ⟨u, hu⟩ := hd
      exact ⟨9 * u, by omega⟩
    exact not_avoids_of_gcd
      (gcd_eq_of_pow_two (t := 3) (by norm_num) h576dvd (by norm_num) h1152)
      (by omega) hlow4608

/-- Interior tariff-1 exclusion (n-227c09dc35): a `Safe`, `LowForm` form
with constant `82` mod `288`, slope `0` mod `288`, avoiding `946` mod `4608`,
and price `1` at every value, has slope divisible by `9` and by `512`
(i.e. `v3(slope) ≥ 2` and `v2(slope) ≥ 9`). No `q ≤ 1` tiny Interior
tariff-1 gate exists. Neither callback is discharged. -/
theorem interior_tariff_one_exclusion {G : ℕ → ℕ} {f : Form}
    (_hsafe : Safe f)
    (hc : f.constant % 288 = 82) (hs : f.slope % 288 = 0)
    (hlow : LowForm f)
    (helig : Avoids f.constant f.slope 4608 946)
    (hprice : ∀ n, price G (value f n) = 1) :
    9 ∣ f.slope ∧ 512 ∣ f.slope := by
  refine ⟨Nat.dvd_of_mod_eq_zero (by omega), ?_⟩
  exact slope_dvd_512 hc hs hlow helig
    (fun n => mod576_ne_of_price_eq_one (hprice n))

/-- Sharpness at form level: `⟨4402, 4608⟩` satisfies every congruence
clause and has price `1` everywhere, with `v2(slope) = 9` exactly.
Book-realizability (Legal/connects/cap) is not claimed. -/
theorem sharpness_4402_4608 (G : ℕ → ℕ) :
    Safe ⟨4402, 4608⟩ ∧ LowForm ⟨4402, 4608⟩ ∧
    Avoids 4402 4608 4608 946 ∧
    ∀ n, price G (value ⟨4402, 4608⟩ n) = 1 := by
  refine ⟨by decide, ⟨by decide, by decide, by decide, by decide⟩,
    by decide, ?_⟩
  intro n
  have hval : value ⟨4402, 4608⟩ n = 4402 + 4608 * n := rfl
  rw [hval]
  have hraised : ¬ Row314OwnThreeFourFive.Raised (4402 + 4608 * n) := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  unfold price
  simp [hraised, show (4402 + 4608 * n) % 576 ≠ 82 by omega]

#print axioms interior_tariff_one_exclusion
#print axioms sharpness_4402_4608

end CollatzConjecture.Row314InteriorTariffExclusion
