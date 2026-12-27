import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseNinthCore

/- Repunit staged slice 10 mod 4096 (lean-d8d5eb25c744).
Staged-remainder disclosed. Class-5 lifts exact at
residues [197, 229, 261, 293]; separation fraction.
NOT established: repunit states, separation in situ,
correction bounds, transfer. Not proved. -/

namespace CollatzConjecture.RepunitPointwiseTenthCore

theorem class5_lifts_mod4096 (k : ℕ) :
    (3 : ZMod 4096) ^ (1024 * k + 197) = 1523 ∧
    (3 : ZMod 4096) ^ (1024 * k + 229) = 2419 ∧
    (3 : ZMod 4096) ^ (1024 * k + 261) = 3315 ∧
    (3 : ZMod 4096) ^ (1024 * k + 293) = 115 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [CollatzConjecture.RepunitPointwiseNinthCore.three_pow_reduce4096] <;> decide

theorem separation_fraction {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 64)
    (hf : |f| < 63 * (13 * 3 ^ S) / 64) :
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

end CollatzConjecture.RepunitPointwiseTenthCore
