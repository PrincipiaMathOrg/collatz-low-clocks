import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseSharpCore

/- Pointwise all-earlier-repunit obstruction, mod-128 slice
(part lean-d8d5eb25c744).  No purchase or buyer claim.

Fourth staged slice: refine the mod-64 split to mod 128.
The order of `3` mod 128 is 32.  The class `n = 5 mod 16`,
which gave `51 = -13 mod 64`, itself splits mod 128:
`n = 5 mod 32` gives `115 = -13 mod 128`, while
`n = 21 mod 32` gives `51`, so the `-13` congruence does not
lift uniformly from mod 64 to mod 128 either - each lift
halves the surviving subclass.  The value `-13` mod 128
occurs only at residue `5` mod 32.  Also a half-threshold
two-sided separation form.

NOT established here: repunit states, leading-term separation,
earliest-odd correction bounds, extension classes, or any
transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.RepunitPointwiseFourthCore

/-- Order of `3` mod 128 divides 32. -/
theorem three_pow_32_mod128 : (3 : ZMod 128) ^ 32 = 1 := by decide

/-- Key reduction mod 128. -/
theorem three_pow_reduce128 (k r : ℕ) :
    (3 : ZMod 128) ^ (32 * k + r) = (3 : ZMod 128) ^ r := by
  rw [pow_add, pow_mul, three_pow_32_mod128, one_pow, one_mul]

/-- The `5 mod 16` class splits mod 128: `115 = -13` versus
`51`, and `51 ≠ -13` in `ZMod 128`. -/
theorem class5_splits_mod128 (k : ℕ) :
    (3 : ZMod 128) ^ (32 * k + 5) = -13
    ∧ (3 : ZMod 128) ^ (32 * k + 21) = 51
    ∧ (51 : ZMod 128) ≠ -13 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [three_pow_reduce128]; decide
  · rw [three_pow_reduce128]; decide

/-- The `13 mod 16` class also splits mod 128: `83` versus
`19`, neither equal to `-13`. -/
theorem class13_splits_mod128 (k : ℕ) :
    (3 : ZMod 128) ^ (32 * k + 13) = 83
    ∧ (3 : ZMod 128) ^ (32 * k + 29) = 19
    ∧ (83 : ZMod 128) ≠ -13
    ∧ (19 : ZMod 128) ≠ -13 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · rw [three_pow_reduce128]; decide
  · rw [three_pow_reduce128]; decide

/-- Value `-13` mod 128 occurs only at residue `5` mod 32:
each lift halves the surviving subclass. -/
theorem eq_neg13_iff128 {k r : ℕ} (hr : r < 32) :
    (3 : ZMod 128) ^ (32 * k + r) = -13 ↔ r = 5 := by
  rw [three_pow_reduce128]
  interval_cases r <;> decide

/-- Half-threshold two-sided separation: errors below half
the threshold on both sides cannot meet. -/
theorem separation_half {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 2)
    (hf : |f| < 13 * 3 ^ S / 2) :
    a + e ≠ b + f := by
  intro h
  have h1 : |a - b| = |f - e| := by
    have : a - b = f - e := by linarith
    rw [this]
  have h2 : |f - e| ≤ |f| + |e| := by
    calc |f - e| ≤ |f| + |-e| := abs_add_le f (-e)
      _ = |f| + |e| := by rw [abs_neg]
  have hpos : (0 : ℝ) < 13 * 3 ^ S := by positivity
  linarith

end CollatzConjecture.RepunitPointwiseFourthCore
