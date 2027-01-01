import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseFourthCore

/- Pointwise all-earlier-repunit obstruction, mod-256 slice
(part lean-d8d5eb25c744).  No purchase or buyer claim.

Fifth staged slice: refine the mod-128 split to mod 256.
The order of `3` mod 256 is 64.  The class `n = 5 mod 32`,
which gave `115 = -13 mod 128`, itself splits mod 256:
`n = 5 mod 64` gives `243 = -13 mod 256`, while
`n = 37 mod 64` gives `115`, so the `-13` congruence does
not lift uniformly from mod 128 to mod 256 either - each
lift halves the surviving subclass.  The value `-13`
mod 256 occurs only at residue `5` mod 64.  Also an
asymmetric-budget two-sided separation form.

NOT established here: repunit states, leading-term
separation, earliest-odd correction bounds, extension
classes, or any transfer to noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.RepunitPointwiseFifthCore

/-- Order of `3` mod 256 divides 64. -/
theorem three_pow_64_mod256 : (3 : ZMod 256) ^ 64 = 1 := by decide

/-- Key reduction mod 256. -/
theorem three_pow_reduce256 (k r : ℕ) :
    (3 : ZMod 256) ^ (64 * k + r) = (3 : ZMod 256) ^ r := by
  rw [pow_add, pow_mul, three_pow_64_mod256, one_pow, one_mul]

/-- The `5 mod 32` class splits mod 256: `243 = -13` versus
`115`, and `115 ≠ -13` in `ZMod 256`.  The full `5 mod 16`
class takes four distinct values mod 256. -/
theorem class5_splits_mod256 (k : ℕ) :
    (3 : ZMod 256) ^ (64 * k + 5) = -13
    ∧ (3 : ZMod 256) ^ (64 * k + 37) = 115
    ∧ (3 : ZMod 256) ^ (64 * k + 21) = 179
    ∧ (3 : ZMod 256) ^ (64 * k + 53) = 51
    ∧ (115 : ZMod 256) ≠ -13 := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · rw [three_pow_reduce256]; decide
  · rw [three_pow_reduce256]; decide
  · rw [three_pow_reduce256]; decide
  · rw [three_pow_reduce256]; decide

/-- The `13 mod 16` class mod 256: `211, 147, 83, 19`,
none equal to `-13`. -/
theorem class13_values_mod256 (k : ℕ) :
    (3 : ZMod 256) ^ (64 * k + 13) = 211
    ∧ (3 : ZMod 256) ^ (64 * k + 29) = 147
    ∧ (3 : ZMod 256) ^ (64 * k + 45) = 83
    ∧ (3 : ZMod 256) ^ (64 * k + 61) = 19
    ∧ (211 : ZMod 256) ≠ -13
    ∧ (19 : ZMod 256) ≠ -13 := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · rw [three_pow_reduce256]; decide
  · rw [three_pow_reduce256]; decide
  · rw [three_pow_reduce256]; decide
  · rw [three_pow_reduce256]; decide

/-- Value `-13` mod 256 occurs only at residue `5` mod 64:
each lift halves the surviving subclass, so no uniform
lift of the `-13` congruence exists at this modulus. -/
theorem eq_neg13_iff256 {k r : ℕ} (hr : r < 64) :
    (3 : ZMod 256) ^ (64 * k + r) = -13 ↔ r = 5 := by
  rw [three_pow_reduce256]
  interval_cases r <;> decide

/-- Asymmetric-budget two-sided separation: errors below
one third and two thirds of the threshold respectively
cannot meet across a full-threshold gap. -/
theorem separation_asymmetric {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 3)
    (hf : |f| < 2 * (13 * 3 ^ S) / 3) :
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

end CollatzConjecture.RepunitPointwiseFifthCore
