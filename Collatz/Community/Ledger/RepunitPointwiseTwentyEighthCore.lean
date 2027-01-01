import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseTwentySeventhCore

/- Repunit staged slice 28 mod 4096 (lean-d8d5eb25c744).
Staged-remainder disclosed. Class-5 lifts exact at
residues [773, 805, 837, 869]; separation fraction.
NOT established: repunit states, separation in situ,
correction bounds, transfer. Not proved. -/

namespace CollatzConjecture.RepunitPointwiseTwentyEighthCore

theorem class5_lifts_mod4096 (k : ℕ) :
    (3 : ZMod 4096) ^ (1024 * k + 773) = 1267 ∧
    (3 : ZMod 4096) ^ (1024 * k + 805) = 2163 ∧
    (3 : ZMod 4096) ^ (1024 * k + 837) = 3059 ∧
    (3 : ZMod 4096) ^ (1024 * k + 869) = 3955 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [CollatzConjecture.RepunitPointwiseNinthCore.three_pow_reduce4096] <;> decide

theorem separation_fraction {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 16777216)
    (hf : |f| < 16777215 * (13 * 3 ^ S) / 16777216) :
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

end CollatzConjecture.RepunitPointwiseTwentyEighthCore
