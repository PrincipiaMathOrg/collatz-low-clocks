import Mathlib
import Collatz.Community.Ledger.TopMergeCRT

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergeCRT lands):
residue source. From 2^s*bd+1 = 3^r and a value of 3^r mod 2^14,
bd mod 2^(14-s) is forced (cancel 2^s against modulus 2^14).
Periodicity: 3^4096 = 1 mod 2^14 (exact-verified, 3^2048 = 8193),
so r mod 4096 determines 3^r mod 2^14. Combined with
TopMergeCRT.pattern_i_full this removes the residue hypothesis
whenever the r-class value 3^r = 2^s*c+1 (mod 2^14) is supplied.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergeResidue

set_option exponentiation.threshold 8192

/-- Cancel 2^s against modulus 2^14. -/
theorem residue_of_pow_mod {s bd c : ℕ} (hs : s ≤ 14)
    (h : 2 ^ s * bd ≡ 2 ^ s * c [MOD 2 ^ 14]) :
    bd ≡ c [MOD 2 ^ (14 - s)] := by
  have h14 : 2 ^ 14 = 2 ^ s * 2 ^ (14 - s) := by
    rw [← pow_add]
    congr 1
    omega
  rcases le_total bd c with hle | hle
  · have hdvd : 2 ^ 14 ∣ 2 ^ s * c - 2 ^ s * bd :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h
    rw [← Nat.mul_sub, h14] at hdvd
    have hdvd2 : 2 ^ (14 - s) ∣ c - bd :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact (Nat.modEq_iff_dvd' hle).mpr hdvd2
  · have hdvd : 2 ^ 14 ∣ 2 ^ s * bd - 2 ^ s * c :=
      (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hle)).mp h.symm
    rw [← Nat.mul_sub, h14] at hdvd
    have hdvd2 : 2 ^ (14 - s) ∣ bd - c :=
      (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s)).mp hdvd
    exact ((Nat.modEq_iff_dvd' hle).mpr hdvd2).symm

/-- Residue source: equation plus 3^r value mod 2^14. -/
theorem residue_source {s r bd c : ℕ} (hs : s ≤ 14)
    (h : 2 ^ s * bd + 1 = 3 ^ r)
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 14]) :
    bd ≡ c [MOD 2 ^ (14 - s)] := by
  apply residue_of_pow_mod hs
  apply Nat.ModEq.add_right_cancel' 1
  rw [h]
  exact hc

/-- Period of 3 modulo 2^14 divides 4096. -/
theorem three_pow_4096 : 3 ^ 4096 ≡ 1 [MOD 2 ^ 14] := by
  norm_num [Nat.ModEq]

/-- Shifting r by 4096 preserves 3^r mod 2^14. -/
theorem three_pow_add_4096 (r : ℕ) :
    3 ^ (r + 4096) ≡ 3 ^ r [MOD 2 ^ 14] := by
  rw [pow_add]
  calc 3 ^ r * 3 ^ 4096 ≡ 3 ^ r * 1 [MOD 2 ^ 14] :=
        Nat.ModEq.mul_left _ three_pow_4096
    _ = 3 ^ r := by ring

/-- Shifting r by any multiple of 4096 preserves 3^r mod 2^14. -/
theorem three_pow_add_mul_4096 (r k : ℕ) :
    3 ^ (r + 4096 * k) ≡ 3 ^ r [MOD 2 ^ 14] := by
  induction k with
  | zero =>
    have hz : r + 4096 * 0 = r := by ring
    rw [hz]
  | succ k ih =>
    have h1 : r + 4096 * (k + 1) = (r + 4096 * k) + 4096 := by ring
    rw [h1]
    exact (three_pow_add_4096 _).trans ih

/-- Residue depends only on r mod 4096 (via a representative). -/
theorem residue_source_class {s r k bd c : ℕ} (hs : s ≤ 14)
    (h : 2 ^ s * bd + 1 = 3 ^ (r + 4096 * k))
    (hc : 3 ^ r ≡ 2 ^ s * c + 1 [MOD 2 ^ 14]) :
    bd ≡ c [MOD 2 ^ (14 - s)] :=
  residue_source hs h ((three_pow_add_mul_4096 r k).trans hc)

/-- r mod 4096 determines 3^r mod 2^14. -/
theorem three_pow_modEq_of_modEq_4096 {r r0 : ℕ}
    (h : r ≡ r0 [MOD 4096]) : 3 ^ r ≡ 3 ^ r0 [MOD 2 ^ 14] := by
  rcases le_total r0 r with hle | hle
  · obtain ⟨k, hk⟩ : 4096 ∣ r - r0 := (Nat.modEq_iff_dvd' hle).mp h.symm
    have hr : r = r0 + 4096 * k := by omega
    rw [hr]
    exact three_pow_add_mul_4096 r0 k
  · obtain ⟨k, hk⟩ : 4096 ∣ r0 - r := (Nat.modEq_iff_dvd' hle).mp h
    have hr : r0 = r + 4096 * k := by omega
    rw [hr]
    exact (three_pow_add_mul_4096 r k).symm

end CollatzConjecture.TopMergeResidue
