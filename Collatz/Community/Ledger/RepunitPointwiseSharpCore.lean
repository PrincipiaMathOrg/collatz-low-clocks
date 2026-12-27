import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseCore
import Collatz.Community.Ledger.RepunitPointwiseSecondCore

/- Pointwise all-earlier-repunit obstruction, mod-64 slice
(part lean-d8d5eb25c744).  No purchase or buyer claim.

Third staged slice: refine the mod-32 class to mod 64.
`3 ^ (16k + r)` for `r = 0..15` takes the sixteen distinct
values `(1,3,9,27,17,51,25,11,33,35,41,59,49,19,57,43)`;
in particular the `r = 5 mod 8` class splits mod 64:
`n = 5 mod 16` gives `51 = -13 mod 64`, while `n = 13 mod 16`
gives `19`, so the `-13` congruence does not lift uniformly
from mod 32 to mod 64 - any lift must separate the two
subclasses.  Also a relative-error separation form: error
below any fixed fraction `c < 1` of the threshold cannot meet.

NOT established here: repunit states, leading-term separation,
earliest-odd correction bounds, extension classes, or any
transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.RepunitPointwiseSharpCore

/-- Mod-64 table, every `k`, residues `0..15`. -/
theorem three_pow_table64 (k : ℕ) :
    (3 : ZMod 64) ^ (16 * k + 0) = 1
    ∧ (3 : ZMod 64) ^ (16 * k + 1) = 3
    ∧ (3 : ZMod 64) ^ (16 * k + 2) = 9
    ∧ (3 : ZMod 64) ^ (16 * k + 3) = 27
    ∧ (3 : ZMod 64) ^ (16 * k + 4) = 17
    ∧ (3 : ZMod 64) ^ (16 * k + 5) = 51
    ∧ (3 : ZMod 64) ^ (16 * k + 6) = 25
    ∧ (3 : ZMod 64) ^ (16 * k + 7) = 11
    ∧ (3 : ZMod 64) ^ (16 * k + 8) = 33
    ∧ (3 : ZMod 64) ^ (16 * k + 9) = 35
    ∧ (3 : ZMod 64) ^ (16 * k + 10) = 41
    ∧ (3 : ZMod 64) ^ (16 * k + 11) = 59
    ∧ (3 : ZMod 64) ^ (16 * k + 12) = 49
    ∧ (3 : ZMod 64) ^ (16 * k + 13) = 19
    ∧ (3 : ZMod 64) ^ (16 * k + 14) = 57
    ∧ (3 : ZMod 64) ^ (16 * k + 15) = 43 := by
  have h16 : (3 : ZMod 64) ^ 16 = 1 := by decide
  have key : ∀ r : ℕ, (3 : ZMod 64) ^ (16 * k + r)
      = (3 : ZMod 64) ^ r := by
    intro r
    rw [pow_add, pow_mul, h16, one_pow, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩ <;> rw [key] <;> decide

/-- The `5 mod 8` class splits mod 64: `51` versus `19`,
and `51 = -13` in `ZMod 64` while `19 ≠ -13`. -/
theorem class5_splits_mod64 (k : ℕ) :
    (3 : ZMod 64) ^ (16 * k + 5) = -13
    ∧ (3 : ZMod 64) ^ (16 * k + 13) = 19
    ∧ (19 : ZMod 64) ≠ -13 := by
  have h := three_pow_table64 k
  refine ⟨?_, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by decide⟩
  rw [h.2.2.2.2.2.1]
  decide

/-- Value `51` mod 64 occurs only at residue `5` mod 16. -/
theorem eq_fiftyone_iff {k r : ℕ} (hr : r < 16) :
    (3 : ZMod 64) ^ (16 * k + r) = 51 ↔ r = 5 := by
  have h16 : (3 : ZMod 64) ^ 16 = 1 := by decide
  have key : (3 : ZMod 64) ^ (16 * k + r)
      = (3 : ZMod 64) ^ r := by
    rw [pow_add, pow_mul, h16, one_pow, one_mul]
  rw [key]
  interval_cases r <;> decide

/-- Relative-error separation: error below a fixed fraction
`c < 1` of the threshold cannot meet. -/
theorem separation_relative {a b e c : ℝ} {S : ℕ}
    (hc : c < 1)
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (herr : |e| ≤ c * (13 * 3 ^ S)) :
    a + e ≠ b := by
  intro h
  have hpos : (0 : ℝ) < 13 * 3 ^ S := by positivity
  have h1 : |a - b| = |e| := by
    have heq : a - b = -e := by linarith
    rw [heq, abs_neg]
  nlinarith [hdist, herr, h1, hpos, hc]

/-- Sanity check: `3^5 = 51`, `3^13 = 19` mod 64. -/
theorem example_split :
    (3 : ZMod 64) ^ 5 = 51 ∧ (3 : ZMod 64) ^ 13 = 19 := by
  decide

end CollatzConjecture.RepunitPointwiseSharpCore
