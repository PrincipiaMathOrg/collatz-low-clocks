import Mathlib
import Collatz.Community.Ledger.ParityWordResidue

/-!
# Forced-word invariance mod `2^f` and the 2-adic record bound (n-27284e00f9 §2)

`T = GuardOorParityPrefix.T` (`n/2` if even, `(3n+1)/2` if odd).
(1) `iter_modEq` : `n ≡ m [MOD 2^(j+r)]` ⇒ `T^j n ≡ T^j m [MOD 2^r]`;
    `parity_eq` : `n ≡ m [MOD 2^f]`, `j < f` ⇒ `T^j n` and `T^j m` have the same parity;
    `parity_add` : the same for `n` and `n + k·2^f`.
(2) `record_v2` : `α ≠ 0` rational, `B₁ ≠ B₂`, `B₁ ≡ B₂ [ZMOD 2^45]` ⇒
    `45 + v₂(α) ≤ v₂(α (B₁ - B₂))` (`padicValRat 2`).  The "same β offset" hypothesis is not
    needed.
-/

namespace CollatzConjecture.ForcedWordInvariance

open GuardOorParityPrefix Function

theorem iter_modEq (j r : ℕ) {n m : ℕ} (h : n ≡ m [MOD 2 ^ (j + r)]) :
    T^[j] n ≡ T^[j] m [MOD 2 ^ r] := by
  induction j generalizing n m with
  | zero => simpa using h
  | succ j ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    apply ih
    apply ParityWordResidue.T_modEq
    rwa [show j + r + 1 = j + 1 + r by omega]

theorem parity_eq {f j n m : ℕ} (h : n ≡ m [MOD 2 ^ f]) (hj : j < f) :
    T^[j] n % 2 = T^[j] m % 2 := by
  have h' : n ≡ m [MOD 2 ^ (j + (f - j))] := by rwa [show j + (f - j) = f by omega]
  exact (iter_modEq j (f - j) h').of_dvd (dvd_pow_self 2 (by omega))

theorem parity_add (f j n k : ℕ) (hj : j < f) :
    T^[j] (n + k * 2 ^ f) % 2 = T^[j] n % 2 :=
  parity_eq (by simp [Nat.ModEq, Nat.add_mul_mod_self_right]) hj

theorem record_v2 (α : ℚ) (hα : α ≠ 0) (B₁ B₂ : ℤ) (hne : B₁ ≠ B₂)
    (h : B₁ ≡ B₂ [ZMOD 2 ^ 45]) :
    45 + padicValRat 2 α ≤ padicValRat 2 (α * ((B₁ - B₂ : ℤ) : ℚ)) := by
  have hd : (2 : ℤ) ^ 45 ∣ B₁ - B₂ := Int.ModEq.dvd h.symm
  have hsub : B₁ - B₂ ≠ 0 := sub_ne_zero.mpr hne
  have hv : 45 ≤ padicValInt 2 (B₁ - B₂) :=
    ((padicValInt_dvd_iff 45 (B₁ - B₂)).mp (by exact_mod_cast hd)).resolve_left hsub
  rw [padicValRat.mul hα (by exact_mod_cast hsub), padicValRat.of_int]
  omega

end CollatzConjecture.ForcedWordInvariance
