import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace B81SubchartsCore

theorem pool_total : 1265 + 579 + 61 + 8 = 1913 := by norm_num

theorem depths_sum : 39 + 37 + 35 + 41 + 29 + 32 + 43 + 49 + 32 + 31 = 368 := by
  norm_num

theorem residues_bounded :
    4103 < 16384 ∧ 4263 < 16384 ∧ 4775 < 16384 ∧ 6279 < 16384 ∧
    8199 < 16384 ∧ 9991 < 16384 ∧ 10919 < 16384 ∧ 12935 < 16384 ∧
    14215 < 16384 ∧ 16135 < 16384 := by norm_num

theorem rebase_class (r u : Nat) : (r + 16384 * u) % 16384 = r % 16384 := by
  omega

/-- Conditional Supported interface: helper bank, binary forests, price
checks and transport are explicit hypotheses. -/
theorem supported_interface {Bank Supported : Prop}
    (h : Bank → Supported) (hb : Bank) : Supported := h hb

end B81SubchartsCore
