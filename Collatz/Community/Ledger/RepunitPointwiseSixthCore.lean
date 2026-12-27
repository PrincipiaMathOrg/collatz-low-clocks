import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseFifthCore

/- Pointwise all-earlier-repunit obstruction, mod-512 slice
(part lean-d8d5eb25c744).  No purchase or buyer claim.
Critic steer disclosed: staged-remainder claiming under
clean-pool exhaustion.

Sixth staged slice: refine to mod 512.  The order of
`3` mod 512 divides 128.  The value `-13` mod 512
occurs only at residue `69` mod 128 -- notably not at
residue `5`, where the value is `243`, so the surviving
subclass does not even stay in the same residue class
as the modulus doubles.

NOT established here: repunit states, leading-term
separation, earliest-odd correction bounds, extension
classes, or any transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.RepunitPointwiseSixthCore

/-- Order of `3` mod 512 divides 128. -/
theorem three_pow_128_mod512 : (3 : ZMod 512) ^ 128 = 1 := by
  decide

/-- Key reduction mod 512. -/
theorem three_pow_reduce512 (k r : ℕ) :
    (3 : ZMod 512) ^ (128 * k + r) = (3 : ZMod 512) ^ r := by
  rw [pow_add, pow_mul, three_pow_128_mod512, one_pow, one_mul]

/-- The `5 mod 16` class mod 512: eight values, `-13`
only at `69`; at `5` the value is `243 ≠ -13`. -/
theorem class5_values_mod512 (k : ℕ) :
    (3 : ZMod 512) ^ (128 * k + 5) = 243
    ∧ (3 : ZMod 512) ^ (128 * k + 37) = 115
    ∧ (3 : ZMod 512) ^ (128 * k + 69) = -13
    ∧ (3 : ZMod 512) ^ (128 * k + 101) = 371
    ∧ (243 : ZMod 512) ≠ -13 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · rw [three_pow_reduce512]; decide
  · rw [three_pow_reduce512]; decide
  · rw [three_pow_reduce512]; decide
  · rw [three_pow_reduce512]; decide

/-- The `13 mod 16` class mod 512 never hits `-13`
at its first four lifts. -/
theorem class13_values_mod512 (k : ℕ) :
    (3 : ZMod 512) ^ (128 * k + 13) = 467
    ∧ (3 : ZMod 512) ^ (128 * k + 45) = 339
    ∧ (3 : ZMod 512) ^ (128 * k + 77) = 211
    ∧ (3 : ZMod 512) ^ (128 * k + 109) = 83
    ∧ (467 : ZMod 512) ≠ -13
    ∧ (83 : ZMod 512) ≠ -13 := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · rw [three_pow_reduce512]; decide
  · rw [three_pow_reduce512]; decide
  · rw [three_pow_reduce512]; decide
  · rw [three_pow_reduce512]; decide

/-- Value `-13` mod 512 occurs only at residue `69`
mod 128. -/
theorem eq_neg13_iff512 {k r : ℕ} (hr : r < 128) :
    (3 : ZMod 512) ^ (128 * k + r) = -13 ↔ r = 69 := by
  rw [three_pow_reduce512]
  interval_cases r <;> decide

/-- Quarter-budget two-sided separation. -/
theorem separation_quarter {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 4)
    (hf : |f| < 3 * (13 * 3 ^ S) / 4) :
    a + e ≠ b + f := by
  intro h
  have h1 : |a - b| = |f - e| := by
    have hfe : a - b = f - e := by linarith
    rw [hfe]
  have h2 : |f - e| ≤ |f| + |e| := by
    calc |f - e| ≤ |f| + |-e| := abs_add_le f (-e)
      _ = |f| + |e| := by rw [abs_neg]
  have hpos : (0 : ℝ) < 13 * 3 ^ S := by positivity
  linarith

end CollatzConjecture.RepunitPointwiseSixthCore
