import Mathlib
import Collatz.Community.Ledger.TopMergeAbstract

/-!
[lean-h] Next-stage draft (do-not-submit until TopMergeResiduePatterns
lands): Nat form of d+2 v2-forcing. Literal numerator divisibility at
ratio 4 is FALSE; the correct statement is exact 2-adic valuation
preservation: if bd = c (mod 2^T), v < T, and 2^v exactly divides
A*c+B, then 2^v exactly divides A*bd+B. Via landed
TopMergeAbstract.v2_forcing_of_congr cast to Int.
mu/Gamma NOT Lean-established.
-/

namespace CollatzConjecture.TopMergeV2Nat

/-- Exact power of 2 dividing `A * bd + B` is forced by the residue
class of `bd` modulo `2 ^ T` when `v < T`. -/
theorem exact_pow_two_dvd_of_modEq {A B bd c v T : ℕ}
    (hcong : bd ≡ c [MOD 2 ^ T]) (hv : v < T)
    (hdvd : 2 ^ v ∣ A * c + B)
    (hnot : ¬ 2 ^ (v + 1) ∣ A * c + B) :
    2 ^ v ∣ A * bd + B ∧ ¬ 2 ^ (v + 1) ∣ A * bd + B := by
  have hcongZ : (bd : ℤ) ≡ (c : ℤ) [ZMOD (2 : ℤ) ^ T] := by
    exact_mod_cast hcong
  have hscale : (2 : ℤ) ^ (v + 1) ∣ (A : ℤ) * (2 : ℤ) ^ T := by
    apply dvd_mul_of_dvd_right _ (A : ℤ)
    exact pow_dvd_pow 2 hv
  have hdvdZ : (2 : ℤ) ^ v ∣ (A : ℤ) * c + B := by exact_mod_cast hdvd
  have hnotZ : ¬ (2 : ℤ) ^ (v + 1) ∣ (A : ℤ) * c + B := by
    intro h
    apply hnot
    exact_mod_cast h
  have hres := CollatzConjecture.TopMergeAbstract.v2_forcing_of_congr
    hdvdZ hnotZ hcongZ hscale
  constructor
  · exact_mod_cast hres.1
  · intro h
    apply hres.2
    exact_mod_cast h

/-- Ratio-4 form: exact valuation `v + 2` at the merged level is
preserved under the same residue hypothesis (the d+2 step). -/
theorem exact_pow_two_dvd_add_two_of_modEq {A B bd c v T : ℕ}
    (hcong : bd ≡ c [MOD 2 ^ T]) (hv : v + 2 < T)
    (hdvd : 2 ^ (v + 2) ∣ A * c + B)
    (hnot : ¬ 2 ^ (v + 2 + 1) ∣ A * c + B) :
    2 ^ (v + 2) ∣ A * bd + B ∧ ¬ 2 ^ (v + 2 + 1) ∣ A * bd + B :=
  exact_pow_two_dvd_of_modEq hcong hv hdvd hnot

end CollatzConjecture.TopMergeV2Nat
