import Mathlib
import Collatz.Community.Ledger.ExceptionalSafetyObstruction

/-!
# Fixed word/`q` exceptional affine family is precision regime

For a fixed forward word (length `n`, odd count `i`, offset `A`) and fixed
`q ≥ 77`, two gate solutions `(k, v, z, m)` and `(k', v', z', m')` with
`17 + 243v = 2^q m`, `z + 1 = 3^(q+2) m`, `2^n (89 + 1296k) = 3^i z + A`
satisfy, by subtraction,

`2^(n+q+4) (k' - k) = 3^(i+q+3) (v' - v)`,

so `3^(i+q+3) ∣ k' - k`. A shifted solution `k' > k` therefore has
`k' ≥ 3^(i+q+3)`, far outside the exceptional range
`(89 + 1296k') 2^i < 2 * 3^i`: the affine family is precision regime
from `j ≥ 1` on. Fixed `(word, q)` exceptional `k` are bounded.
-/

namespace CollatzConjecture.ExceptionalAffineFamily

/-- Two solutions of the same fixed-word/`q` gate equation differ by a
multiple of `3^(i+q+3)` in `k`. -/
theorem dvd_sub_of_solutions {n i A q k v z m k' v' z' m' : ℕ}
    (ht : 17 + 243 * v = 2 ^ q * m) (hz : z + 1 = 3 ^ (q + 2) * m)
    (heq : 2 ^ n * (89 + 1296 * k) = 3 ^ i * z + A)
    (ht' : 17 + 243 * v' = 2 ^ q * m') (hz' : z' + 1 = 3 ^ (q + 2) * m')
    (heq' : 2 ^ n * (89 + 1296 * k') = 3 ^ i * z' + A)
    (hk : k < k') :
    3 ^ (i + q + 3) ∣ k' - k ∧ v < v' ∧
      2 ^ (n + q + 4) * (k' - k) = 3 ^ (i + q + 3) * (v' - v) := by
  -- Per-solution identity `2^q (z+1) = 3^(q+2) (17 + 243v)` in `ℤ`.
  have hz2 : (2 : ℤ) ^ q * (z + 1) = 3 ^ (q + 2) * (17 + 243 * v) := by
    have hzZ : (z : ℤ) + 1 = 3 ^ (q + 2) * m := by exact_mod_cast hz
    have htZ : (17 : ℤ) + 243 * v = 2 ^ q * m := by exact_mod_cast ht
    linear_combination (2 : ℤ) ^ q * hzZ - 3 ^ (q + 2) * htZ
  have hz2' : (2 : ℤ) ^ q * (z' + 1) = 3 ^ (q + 2) * (17 + 243 * v') := by
    have hzZ : (z' : ℤ) + 1 = 3 ^ (q + 2) * m' := by exact_mod_cast hz'
    have htZ : (17 : ℤ) + 243 * v' = 2 ^ q * m' := by exact_mod_cast ht'
    linear_combination (2 : ℤ) ^ q * hzZ - 3 ^ (q + 2) * htZ
  have heqZ : (2 : ℤ) ^ n * (89 + 1296 * k) = 3 ^ i * z + A := by
    exact_mod_cast heq
  have heqZ' : (2 : ℤ) ^ n * (89 + 1296 * k') = 3 ^ i * z' + A := by
    exact_mod_cast heq'
  -- Subtract, multiplied through: `81 * key`.
  have h81 : 81 * ((2 : ℤ) ^ (n + q + 4) * (k' - k))
      = 81 * (3 ^ (i + q + 3) * (v' - v)) := by
    simp only [pow_add] at *
    push_cast at *
    linear_combination (2 : ℤ) ^ q * (heqZ' - heqZ) + 3 ^ i * (hz2' - hz2)
  have hkeyZ : (2 : ℤ) ^ (n + q + 4) * (k' - k)
      = 3 ^ (i + q + 3) * (v' - v) :=
    mul_left_cancel₀ (by norm_num) h81
  have hv : v < v' := by
    by_contra hcon
    push_neg at hcon
    have hL : (0 : ℤ) < 2 ^ (n + q + 4) * (k' - k) := by
      apply mul_pos (by positivity)
      have hkZ : (k : ℤ) < k' := by exact_mod_cast hk
      linarith
    have hR : (3 : ℤ) ^ (i + q + 3) * (v' - v) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have : (v' : ℤ) ≤ v := by exact_mod_cast hcon
      linarith
    linarith [hkeyZ]
  have hkey : 2 ^ (n + q + 4) * (k' - k) = 3 ^ (i + q + 3) * (v' - v) := by
    have h := hkeyZ
    rw [← Nat.cast_sub hk.le, ← Nat.cast_sub hv.le] at h
    exact_mod_cast h
  have hdvd : 3 ^ (i + q + 3) ∣ k' - k := by
    have hcop : Nat.Coprime (3 ^ (i + q + 3)) (2 ^ (n + q + 4)) :=
      Nat.Coprime.pow _ _ (by norm_num)
    have hd : 3 ^ (i + q + 3) ∣ 2 ^ (n + q + 4) * (k' - k) :=
      ⟨v' - v, hkey⟩
    exact hcop.dvd_of_dvd_mul_left hd
  exact ⟨hdvd, hv, hkey⟩

/-- A shifted solution is not exceptional: precision regime from `j ≥ 1`. -/
theorem shifted_not_exceptional {n i A q k v z m k' v' z' m' : ℕ}
    (hq : 77 ≤ q)
    (ht : 17 + 243 * v = 2 ^ q * m) (hz : z + 1 = 3 ^ (q + 2) * m)
    (heq : 2 ^ n * (89 + 1296 * k) = 3 ^ i * z + A)
    (ht' : 17 + 243 * v' = 2 ^ q * m') (hz' : z' + 1 = 3 ^ (q + 2) * m')
    (heq' : 2 ^ n * (89 + 1296 * k') = 3 ^ i * z' + A)
    (hk : k < k') :
    3 ^ (i + q + 3) ≤ k' ∧
      ¬ (89 + 1296 * k') * 2 ^ i < 2 * 3 ^ i := by
  obtain ⟨hdvd, -, -⟩ := dvd_sub_of_solutions ht hz heq ht' hz' heq' hk
  have hle : 3 ^ (i + q + 3) ≤ k' - k :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hk) hdvd
  have hk' : 3 ^ (i + q + 3) ≤ k' := le_trans hle (Nat.sub_le k' k)
  refine ⟨hk', ?_⟩
  intro hexc
  have hpow : 3 ^ i * 3 ^ 80 ≤ 3 ^ (i + q + 3) := by
    rw [show i + q + 3 = i + (q + 3) by omega, pow_add]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  have h2i : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
  nlinarith [hexc, hk', hpow, h2i,
    Nat.mul_le_mul_right (2 ^ i) hk',
    pow_pos (show 0 < 3 by norm_num) i]

/-- Fixed word/`q`: exceptional `k` are bounded, `648k < 3^i` in
particular `k < 3^i`. -/
theorem exceptional_k_bound {i k : ℕ}
    (hexc : (89 + 1296 * k) * 2 ^ i < 2 * 3 ^ i) :
    648 * k * 2 ^ i < 3 ^ i ∧ k < 3 ^ i := by
  have hpos : 0 < 2 ^ i := pow_pos (by norm_num) i
  constructor
  · nlinarith [hexc, hpos]
  · nlinarith [hexc, hpos, Nat.mul_le_mul_left k hpos]

end CollatzConjecture.ExceptionalAffineFamily
