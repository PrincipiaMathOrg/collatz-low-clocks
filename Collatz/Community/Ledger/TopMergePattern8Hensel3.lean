import Mathlib
import Collatz.Community.Ledger.TopMergePattern8Hensel2

/-!
[lean-h] Pattern8 Hensel level 131072, modulus 2^19 (period 131072,
exact-verified 3^131072 = 1 mod 2^19). Bad branch r = 6352 mod 65536
splits: r = 71888 mod 131072 gives bd = 1721 mod 8192,
123957*bd+1971 = 4096 mod 8192, exact valuation 12 forced;
r = 6352 mod 131072 gives bd = 5817 mod 8192,
123957*bd+1971 = 0 mod 8192, only 2^13 dividing forced
(the exact valuation varies, e.g. 14, 13, 15 for k = 0, 1, 2).
mu/Gamma NOT Lean-established. Collatz not proved.
-/

namespace CollatzConjecture.TopMergePattern8Hensel3

set_option exponentiation.threshold 262144

/-- Cancel 2^s against modulus 2^19. -/
theorem residue_of_pow_mod19 {s bd c : ℕ} (hs : s ≤ 19)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 19]) :
    bd ≡ c [MOD 2 ^ (19 - s)] := by
  have h19 : 2 ^ 19 = 2 ^ s * 2 ^ (19 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 19 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h19] at hdvd
    have hdvd2 : 2 ^ (19 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 19 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h19] at hdvd
    have hdvd2 : 2 ^ (19 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source at modulus 2^19. -/
theorem residue_source19 {s r bd c : ℕ} (hs : s ≤ 19)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 19]) :
    bd ≡ c [MOD 2 ^ (19 - s)] := by
  apply residue_of_pow_mod19 hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^19 divides 131072. -/
theorem three_pow_131072 : 3 ^ 131072 ≡ 1 [MOD 2 ^ 19] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 131072 preserves 3^r mod 2^19. -/
theorem three_pow_add_131072 (r : ℕ) :
    3 ^ (r + 131072) ≡ 3 ^ r [MOD 2 ^ 19] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 131072 ≡ 3 ^ r * 1 [MOD 2 ^ 19] :=
        Nat.ModEq.mul_left _ three_pow_131072
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 131072 preserves 3^r mod 2^19. -/
theorem three_pow_add_mul_131072 (r k : ℕ) :
    3 ^ (r + 131072 * k) ≡ 3 ^ r [MOD 2 ^ 19] := by
  induction k with
  | zero =>
    have hz : r + 131072 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 131072 * (k + 1) = (r + 131072 * k) + 131072 := by ring
    rw [h1]
    exact (three_pow_add_131072 _).trans ih

/-- r mod 131072 determines 3^r mod 2^19. -/
theorem three_pow_modEq_of_modEq_131072 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 131072]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 19] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 131072 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 131072 * k := by omega
    rw [hr]
    exact three_pow_add_mul_131072 r0 k
  · obtain ⟨k, hk⟩ : 131072 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 131072 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_131072 r k).symm

/-- Exact branch bd residue: r = 71888 mod 131072 gives bd = 1721 mod 8192. -/
theorem bd_modEq_1721 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 71888 [MOD 131072]) :
    bd ≡ 1721 [MOD 2 ^ 13] := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 1721 + 1 [MOD 2 ^ 19] :=
    (three_pow_modEq_of_modEq_131072 hr0).trans (by norm_num [Nat.ModEq])
  exact residue_source19 (by norm_num) h hc

/-- Bad branch bd residue: r = 6352 mod 131072 gives bd = 5817 mod 8192. -/
theorem bd_modEq_5817 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 6352 [MOD 131072]) :
    bd ≡ 5817 [MOD 2 ^ 13] := by
  have hc : 3 ^ r ≡ 2 ^ 6 * 5817 + 1 [MOD 2 ^ 19] :=
    (three_pow_modEq_of_modEq_131072 hr0).trans (by norm_num [Nat.ModEq])
  exact residue_source19 (by norm_num) h hc

/-- Pattern8, Hensel level-131072 exact branch: exact valuation 12. -/
theorem pattern_8b0bb_exact12_v2 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 71888 [MOD 131072]) :
    2 ^ 12 ∣ 123957 * bd + 1971 ∧ ¬ 2 ^ (12 + 1) ∣ 123957 * bd + 1971 := by
  have hcong := bd_modEq_1721 h hr0
  have hE : 123957 * bd + 1971 ≡ 4096 [MOD 2 ^ 13] :=
    ((hcong.mul_left 123957).add_right 1971).trans (by norm_num [Nat.ModEq])
  have hmod : (123957 * bd + 1971) % 8192 = 4096 := hE
  generalize 123957 * bd + 1971 = E at hmod ⊢
  constructor <;> omega

/-- Pattern8, Hensel level-131072 exact branch: odd-quotient form. -/
theorem pattern_8b0bb_exact12_odd_quotient {bd r : ℕ}
    (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 71888 [MOD 131072]) :
    ∃ m : ℕ, 123957 * bd + 1971 = 2 ^ 12 * m ∧ Odd m := by
  have hcong := bd_modEq_1721 h hr0
  have hE : 123957 * bd + 1971 ≡ 4096 [MOD 2 ^ 13] :=
    ((hcong.mul_left 123957).add_right 1971).trans (by norm_num [Nat.ModEq])
  have hmod : (123957 * bd + 1971) % 8192 = 4096 := hE
  generalize 123957 * bd + 1971 = E at hmod ⊢
  exact ⟨E / 4096, by omega, ⟨(E / 4096 - 1) / 2, by omega⟩⟩

/-- Pattern8, Hensel level-131072 bad branch: only 2^13 dividing forced. -/
theorem pattern_8b0bb_dvd13 {bd r : ℕ} (h : 2 ^ 6 * bd + 1 = 3 ^ r)
    (hr0 : r ≡ 6352 [MOD 131072]) :
    2 ^ 13 ∣ 123957 * bd + 1971 := by
  have hcong := bd_modEq_5817 h hr0
  have hE : 123957 * bd + 1971 ≡ 0 [MOD 2 ^ 13] :=
    ((hcong.mul_left 123957).add_right 1971).trans (by norm_num [Nat.ModEq])
  have hmod : (123957 * bd + 1971) % 8192 = 0 := hE
  generalize 123957 * bd + 1971 = E at hmod ⊢
  omega

end CollatzConjecture.TopMergePattern8Hensel3
