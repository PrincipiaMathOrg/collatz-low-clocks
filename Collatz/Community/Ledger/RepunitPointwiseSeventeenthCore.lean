import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseSixteenthCore

/- Repunit staged slice 17 mod 4096 (lean-d8d5eb25c744).
Staged-remainder disclosed. Class-5 lifts exact at
residues [421, 453, 485, 517]; separation fraction.
NOT established: repunit states, separation in situ,
correction bounds, transfer. Not proved. -/

namespace CollatzConjecture.RepunitPointwiseSeventeenthCore

theorem class5_lifts_mod4096 (k : ℕ) :
    (3 : ZMod 4096) ^ (1024 * k + 421) = 3699 ∧
    (3 : ZMod 4096) ^ (1024 * k + 453) = 499 ∧
    (3 : ZMod 4096) ^ (1024 * k + 485) = 1395 ∧
    (3 : ZMod 4096) ^ (1024 * k + 517) = 2291 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [CollatzConjecture.RepunitPointwiseNinthCore.three_pow_reduce4096] <;> decide

theorem separation_fraction {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 8192)
    (hf : |f| < 8191 * (13 * 3 ^ S) / 8192) :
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

end CollatzConjecture.RepunitPointwiseSeventeenthCore
