import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace ShieldMerger112Core

theorem b_residue_576 (q : Nat) :
    (18122410868333393457428513662162 +
      102679698618486581521232959635456 * q) % 576 = 82 := by
  have h1 : 18122410868333393457428513662162 % 576 = 82 := by norm_num
  have h2 : 102679698618486581521232959635456 % 576 = 0 := by norm_num
  omega

theorem b_residue_288 (q : Nat) :
    (18122410868333393457428513662162 +
      102679698618486581521232959635456 * q) % 288 = 82 := by
  have h := b_residue_576 q
  omega

theorem clocks_equal (j : Nat) : 35 + 16 + j = 39 + (14 - 4) + (j + 2) := by omega

theorem clock_total (j : Nat) : 35 + 16 + j = 51 + j := by omega

theorem fraction_132 : (132 : Rat) / 2048 = 33 / 512 := by norm_num

theorem merger_clock (i : Nat) : 112 + i >= 112 := by omega

/-- Conditional Paid interface: DepthEightPowerCallback.demand, Shield,
equal-clock merge and the accepted-residue table are explicit hypotheses,
not established here. -/
theorem paid_interface {Paid GuardNeg : Prop}
    (h : Paid → GuardNeg) (hp : Paid) : GuardNeg := h hp

end ShieldMerger112Core
