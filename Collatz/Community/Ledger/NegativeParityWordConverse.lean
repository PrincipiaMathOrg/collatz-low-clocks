import Mathlib
import Collatz.Community.Ledger.NegativeParityWord

/-!
# Residues mod `2^t` determine the negative parity word (converse of `modEq_of_parity`)

Together with `NegativeParityWord.modEq_of_parity`: two integers share their first `t`
parities under `F` iff they agree mod `2^t`, so the `2^t` parity words of length `t`
correspond bijectively to the residues mod `2^t` (the shell count of n-44e78e9066).
-/

namespace CollatzConjecture.NegativeParityWord


theorem F_modEq {t : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD 2 ^ (t + 1)]) : F x ≡ F y [ZMOD 2 ^ t] := by
  have hp : x % 2 = y % 2 := by
    have := Int.ModEq.of_dvd (pow_dvd_pow 2 (Nat.succ_le_succ (Nat.zero_le t))) h
    simpa [Int.ModEq] using this
  have h1 := one_step hp
  apply Int.modEq_iff_dvd.2
  have hxy : (2 : ℤ) ^ (t + 1) ∣ x - y := Int.modEq_iff_dvd.1 h.symm
  have h2 : (2 : ℤ) ^ (t + 1) ∣ 2 * (F x - F y) := by
    rw [h1]; exact dvd_mul_of_dvd_right hxy _
  rw [pow_succ'] at h2
  have h3 := (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).1 h2
  rw [← neg_sub]; exact dvd_neg.2 h3

/-- Agreement mod `2^t` forces the same first `t` parities. -/
theorem parity_of_modEq : ∀ (t : ℕ) (x y : ℤ), x ≡ y [ZMOD 2 ^ t] →
    ∀ i < t, F^[i] x % 2 = F^[i] y % 2
  | 0, _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | t + 1, x, y, h => by
    intro i hi
    rcases i with _ | i
    · have := Int.ModEq.of_dvd (pow_dvd_pow 2 (Nat.succ_le_succ (Nat.zero_le t))) h
      simpa [Int.ModEq] using this
    · simp only [Function.iterate_succ_apply]
      exact parity_of_modEq t (F x) (F y) (F_modEq h) i (by omega)

/-- The parity word of length `t` determines and is determined by the residue mod `2^t`. -/
theorem parity_iff_modEq {t : ℕ} {x y : ℤ} :
    (∀ i < t, F^[i] x % 2 = F^[i] y % 2) ↔ x ≡ y [ZMOD 2 ^ t] :=
  ⟨modEq_of_parity, parity_of_modEq t x y⟩

end CollatzConjecture.NegativeParityWord
