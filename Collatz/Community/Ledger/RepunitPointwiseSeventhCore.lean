import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseSixthCore

/- Pointwise all-earlier-repunit obstruction,
mod-1024 slice (part lean-d8d5eb25c744).
Staged-remainder claiming under clean-pool
exhaustion disclosed; no buyer claim.

Seventh staged slice: refine to mod 1024. Order
of 3 divides 256; -13 occurs at residue 69 in
the 5-mod-16 lifts, other lifts exact values
243/115/883/755/627/499/371, none -13.

NOT established: repunit states, leading-term
separation, earliest-odd correction bounds,
extension classes, transfer to either open
step. Collatz is not proved. -/

namespace CollatzConjecture.RepunitPointwiseSeventhCore

open CollatzConjecture.RepunitPointwiseSixthCore

/-- Order of `3` mod 1024 divides 256. -/
theorem three_pow_256_mod1024 :
    (3 : ZMod 1024) ^ 256 = 1 := by
  decide

/-- Key reduction mod 1024. -/
theorem three_pow_reduce1024 (k r : ℕ) :
    (3 : ZMod 1024) ^ (256 * k + r)
      = (3 : ZMod 1024) ^ r := by
  rw [pow_add, pow_mul, three_pow_256_mod1024,
    one_pow, one_mul]

/-- The `5 mod 16` lifts mod 1024: `-13` only
at `69` among the eight lifts. -/
theorem class5_values_mod1024 (k : ℕ) :
    (3 : ZMod 1024) ^ (256 * k + 5) = 243
    ∧ (3 : ZMod 1024) ^ (256 * k + 37) = 115
    ∧ (3 : ZMod 1024) ^ (256 * k + 69) = -13
    ∧ (3 : ZMod 1024) ^ (256 * k + 101) = 883
    ∧ (3 : ZMod 1024) ^ (256 * k + 133) = 755
    ∧ (3 : ZMod 1024) ^ (256 * k + 165) = 627
    ∧ (3 : ZMod 1024) ^ (256 * k + 197) = 499
    ∧ (3 : ZMod 1024) ^ (256 * k + 229) = 371 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [three_pow_reduce1024] <;> decide

/-- The `13 mod 16` lifts mod 1024 never `-13`. -/
theorem class13_values_mod1024 (k : ℕ) :
    (3 : ZMod 1024) ^ (256 * k + 13) = 979
    ∧ (3 : ZMod 1024) ^ (256 * k + 45) = 851
    ∧ (3 : ZMod 1024) ^ (256 * k + 77) = 723
    ∧ (3 : ZMod 1024) ^ (256 * k + 109) = 595 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [three_pow_reduce1024] <;> decide

/-- Eighth-budget two-sided separation. -/
theorem separation_eighth {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 8)
    (hf : |f| < 7 * (13 * 3 ^ S) / 8) :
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

end CollatzConjecture.RepunitPointwiseSeventhCore
