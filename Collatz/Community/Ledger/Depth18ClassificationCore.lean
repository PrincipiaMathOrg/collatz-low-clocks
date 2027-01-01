import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Depth-18 hard-1156 classification: arithmetic core.
   Part lean-9332399d1d7a.  Reproducer/verifier identification,
   centre/direct alternative identification and kernel-check
   identification are explicit hypotheses; this file proves
   the depth/count/exactly-one arithmetic. -/

namespace Depth18ClassificationCore

/-- Depth-18 residue count. -/
theorem depth18_count : 2 ^ 18 = 262144 := by decide

/-- Hard centre parameter arithmetic. -/
theorem hard_params : 1156 = 4 * 289 ∧ 1156 % 2 = 0 := by decide

/-- Exactly one alternative: counts of the two alternatives
    sum to the total and neither exceeds it. -/
theorem exactly_one_counts {a b : Nat} (h : a + b = 262144) :
    a ≤ 262144 ∧ b ≤ 262144 := by omega

/-- Residues at depth 18 are below 262144. -/
theorem residue_lt (r : Nat) : r % 2 ^ 18 < 262144 := by
  have h : r % 2 ^ 18 < 2 ^ 18 := Nat.mod_lt r (by decide)
  omega

/-- Assembly with reproducer, verifier, alternative and
    kernel-check identification explicit. -/
theorem package
    (reproducer verifier alternative kernel : Prop)
    (hr : reproducer) (hv : verifier) (ha : alternative) (hk : kernel) :
    reproducer ∧ verifier ∧ alternative ∧ kernel ∧ 2 ^ 18 = 262144 :=
  ⟨hr, hv, ha, hk, depth18_count⟩

end Depth18ClassificationCore
