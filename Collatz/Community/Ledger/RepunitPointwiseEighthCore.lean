import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseSeventhCore

/- Pointwise all-earlier-repunit obstruction,
mod-2048 slice (part lean-d8d5eb25c744).
Staged-remainder claiming under clean-pool
exhaustion disclosed; no buyer claim.

Eighth staged slice: refine to mod 2048. Order
of 3 divides 512; -13 occurs at residue 69 in
the 5-mod-16 lifts, other lifts exact values
243/1139/883/1779/627/1523/371, none -13.

NOT established: repunit states, leading-term
separation, earliest-odd correction bounds,
extension classes, transfer to either open
step. Collatz is not proved. -/

namespace CollatzConjecture.RepunitPointwiseEighthCore

/-- Order of `3` mod 2048 divides 512. -/
theorem three_pow_512_mod2048 :
    (3 : ZMod 2048) ^ 512 = 1 := by
  decide

/-- Key reduction mod 2048. -/
theorem three_pow_reduce2048 (k r : ℕ) :
    (3 : ZMod 2048) ^ (512 * k + r)
      = (3 : ZMod 2048) ^ r := by
  rw [pow_add, pow_mul, three_pow_512_mod2048,
    one_pow, one_mul]

/-- The `5 mod 16` lifts mod 2048: `-13` only
at `69` among the eight lifts. -/
theorem class5_values_mod2048 (k : ℕ) :
    (3 : ZMod 2048) ^ (512 * k + 5) = 243
    ∧ (3 : ZMod 2048) ^ (512 * k + 37) = 1139
    ∧ (3 : ZMod 2048) ^ (512 * k + 69) = -13
    ∧ (3 : ZMod 2048) ^ (512 * k + 101) = 883
    ∧ (3 : ZMod 2048) ^ (512 * k + 133) = 1779
    ∧ (3 : ZMod 2048) ^ (512 * k + 165) = 627
    ∧ (3 : ZMod 2048) ^ (512 * k + 197) = 1523
    ∧ (3 : ZMod 2048) ^ (512 * k + 229) = 371 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [three_pow_reduce2048] <;> decide

/-- Sixteenth-budget two-sided separation. -/
theorem separation_sixteenth {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 16)
    (hf : |f| < 15 * (13 * 3 ^ S) / 16) :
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

end CollatzConjecture.RepunitPointwiseEighthCore
