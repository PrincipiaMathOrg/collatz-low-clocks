import Mathlib

/-!
Gap45 DP upward-rounding preservation
(lean-5b97cae2df23, thinking-h n-073b0fe095 /
mingying n-60fdb37afa).

Abstract step only.  If `b >= D` is a maintained upper bound
and the exact next value is `v = 3 * b` or `v = b - 2 ^ t`,
then rounding `v` UP to a multiple of a positive width `w`
(in particular the m-bit mantissa width
`w = 2 ^ max(0, bitlen(v) - m)`, with
`bitlen(v) = Nat.log2 v + 1` for `v > 0`) gives
`roundUp w v >= v >= D'`, where `D' = 3 * D` resp.
`D' = D - 2 ^ t`.  Also `v <= 0` implies `D' <= 0`, so a
nonpositive rounded state certifies the exact state has
terminated.  The rounding error is `< w` for `v > 0`.

Consumer: gap45 length-bound DP `<= 7421976150166` toward
S-cover Below r14 / PowerHeightReduction.At.  The cap
inequality and the lift lemma are separate and are NOT
formalized here; no DP count is asserted here.
-/

namespace Collatz.Community.Ledger.Gap45DpRounding

/-- Round `v` up to a multiple of the width `w`.
For `v <= 0` the value is kept exact (the mantissa width
is then `1` in the DP, so this is the same rounding). -/
def roundUp (w : ℕ) (v : ℤ) : ℤ :=
  if 0 < v then (((v.toNat + w - 1) / w) * w : ℕ) else v

/-- m-bit mantissa width for a natural `v`:
`2 ^ (bitlen(v) - m)` with truncated subtraction, i.e.
`2 ^ max(0, bitlen(v) - m)`, `bitlen(v) = Nat.log2 v + 1`. -/
def mantissaWidth (m v : ℕ) : ℕ :=
  2 ^ (Nat.log2 v + 1 - m)

theorem mantissaWidth_pos (m v : ℕ) : 0 < mantissaWidth m v :=
  pow_pos (by norm_num) _

theorem mantissaWidth_eq_pow_max (m v : ℕ) :
    mantissaWidth m v = 2 ^ (max (Nat.log2 v + 1 - m) 0) := by
  simp [mantissaWidth]

/-- Round up to an m-bit mantissa. -/
def roundUpMantissa (m : ℕ) (v : ℤ) : ℤ :=
  roundUp (mantissaWidth m v.toNat) v

theorem roundUp_of_nonpos {w : ℕ} {v : ℤ} (hv : v ≤ 0) :
    roundUp w v = v := by
  unfold roundUp
  rw [if_neg (by omega)]

/-- Core ceil-to-multiple bound on naturals:
`n <= ceil(n / w) * w` for `0 < w`, in the
`(n + w - 1) / w * w` form. -/
theorem le_ceil_mul {w n : ℕ} (hw : 0 < w) :
    n ≤ ((n + w - 1) / w) * w := by
  rw [mul_comm]
  have hdiv := Nat.div_add_mod (n + w - 1) w
  have hmod : (n + w - 1) % w < w := Nat.mod_lt _ hw
  omega

/-- Rounding error bound on naturals:
`ceil(n / w) * w < n + w` for `0 < w`. -/
theorem ceil_mul_lt_add {w n : ℕ} (hw : 0 < w) :
    ((n + w - 1) / w) * w < n + w := by
  rw [mul_comm]
  have hdiv := Nat.div_add_mod (n + w - 1) w
  have hmod : (n + w - 1) % w < w := Nat.mod_lt _ hw
  omega

theorem le_roundUp {w : ℕ} (hw : 0 < w) (v : ℤ) :
    v ≤ roundUp w v := by
  by_cases hv : 0 < v
  · unfold roundUp
    rw [if_pos hv]
    have h := le_ceil_mul (w := w) (n := v.toNat) hw
    have hcast : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (by omega)
    have h2 : (v.toNat : ℤ) ≤ (((v.toNat + w - 1) / w) * w : ℕ) := by
      exact_mod_cast h
    omega
  · rw [roundUp_of_nonpos (by omega)]

theorem roundUp_lt_add {w : ℕ} (hw : 0 < w) {v : ℤ} (hv : 0 < v) :
    roundUp w v < v + (w : ℤ) := by
  unfold roundUp
  rw [if_pos hv]
  have h := ceil_mul_lt_add (w := w) (n := v.toNat) hw
  have hcast : (v.toNat : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have h2 : ((((v.toNat + w - 1) / w) * w : ℕ) : ℤ)
      < (v.toNat : ℤ) + (w : ℤ) := by
    exact_mod_cast h
  omega

theorem le_roundUpMantissa (m : ℕ) (v : ℤ) :
    v ≤ roundUpMantissa m v :=
  le_roundUp (mantissaWidth_pos m v.toNat) v

/-- Triple step: `D <= b` gives `3 * D <= 3 * b <= roundUp w (3 * b)`,
and `3 * b <= 0` implies `3 * D <= 0`. -/
theorem triple_step {w : ℕ} (hw : 0 < w) {D b : ℤ} (hDb : D ≤ b) :
    3 * D ≤ 3 * b ∧ 3 * b ≤ roundUp w (3 * b)
      ∧ (3 * b ≤ 0 → 3 * D ≤ 0) := by
  refine ⟨by omega, le_roundUp hw _, fun hv => by omega⟩

/-- Subtract step: `D <= b` gives
`D - 2 ^ t <= b - 2 ^ t <= roundUp w (b - 2 ^ t)`,
and `b - 2 ^ t <= 0` implies `D - 2 ^ t <= 0`. -/
theorem sub_step {w : ℕ} (hw : 0 < w) {D b : ℤ} (hDb : D ≤ b)
    (t : ℕ) :
    D - (2 : ℤ) ^ t ≤ b - (2 : ℤ) ^ t
      ∧ b - (2 : ℤ) ^ t ≤ roundUp w (b - (2 : ℤ) ^ t)
      ∧ (b - (2 : ℤ) ^ t ≤ 0 → D - (2 : ℤ) ^ t ≤ 0) := by
  refine ⟨by omega, le_roundUp hw _, fun hv => by omega⟩

/-- Packaged preservation, exactly the DP step shape:
either the triple step or a subtract step, with the exact
companion value `D'` tracking `D` the same way. -/
theorem rounding_preserves {w : ℕ} (hw : 0 < w)
    {D b v D' : ℤ} (hDb : D ≤ b)
    (hstep : (v = 3 * b ∧ D' = 3 * D)
      ∨ ∃ t : ℕ, v = b - (2 : ℤ) ^ t ∧ D' = D - (2 : ℤ) ^ t) :
    D' ≤ v ∧ v ≤ roundUp w v ∧ (v ≤ 0 → D' ≤ 0) := by
  rcases hstep with ⟨hv, hD'⟩ | ⟨t, hv, hD'⟩
  · subst hv
    subst hD'
    exact triple_step hw hDb
  · subst hv
    subst hD'
    exact sub_step hw hDb t

/-- Mantissa-width specialization of the packaged step:
rounding the exact next value up to an m-bit mantissa
preserves the upper-bound invariant. -/
theorem rounding_preserves_mantissa (m : ℕ)
    {D b v D' : ℤ} (hDb : D ≤ b)
    (hstep : (v = 3 * b ∧ D' = 3 * D)
      ∨ ∃ t : ℕ, v = b - (2 : ℤ) ^ t ∧ D' = D - (2 : ℤ) ^ t) :
    D' ≤ v ∧ v ≤ roundUpMantissa m v ∧ (v ≤ 0 → D' ≤ 0) :=
  rounding_preserves (mantissaWidth_pos m v.toNat) hDb hstep

end Collatz.Community.Ledger.Gap45DpRounding
