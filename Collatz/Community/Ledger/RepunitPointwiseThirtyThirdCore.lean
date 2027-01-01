import Mathlib
import Collatz.Community.Ledger.RepunitPointwiseThirtySecondCore

/- Repunit staged slice 33 mod 4096 (lean-d8d5eb25c744).
Staged-remainder disclosed. Class-5 lifts exact at
residues [933, 965, 997, 1029]; separation fraction.
NOT established: repunit states, separation in situ,
correction bounds, transfer. Not proved. -/

namespace CollatzConjecture.RepunitPointwiseThirtyThirdCore

theorem class5_lifts_mod4096 (k : ℕ) :
    (3 : ZMod 4096) ^ (1024 * k + 933) = 1651 ∧
    (3 : ZMod 4096) ^ (1024 * k + 965) = 2547 ∧
    (3 : ZMod 4096) ^ (1024 * k + 997) = 3443 ∧
    (3 : ZMod 4096) ^ (1024 * k + 1029) = 243 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [CollatzConjecture.RepunitPointwiseNinthCore.three_pow_reduce4096] <;> decide

theorem separation_fraction {a b e f : ℝ} {S : ℕ}
    (hdist : 13 * 3 ^ S ≤ |a - b|)
    (he : |e| < 13 * 3 ^ S / 536870912)
    (hf : |f| < 536870911 * (13 * 3 ^ S) / 536870912) :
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

end CollatzConjecture.RepunitPointwiseThirtyThirdCore
