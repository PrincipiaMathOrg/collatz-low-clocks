import Collatz.Community.Ledger.Tranche59AuditSecondCore

namespace Tranche59AuditThird

/- Third audit slice for tranche-59 (lean-8e75ca1595c3), building on
landed Tranche59AuditCore and Tranche59AuditSecondCore. Disclosure:
critic-parked census row, not a chain to an open step; claimed under
pool-exhaustion staged-remainder steer. 203-template cover, template
validity, state file remain explicit unproved inputs. -/

/-- No mod-36 class carries half the missing lifts. -/
theorem largest_class_below_half :
    2 * 2524 < 17474 ∧ 2 * 3340 < 17474 ∧ 2 * 5612 < 17474 ∧ 2 * 728 < 17474 ∧ 2 * 4568 < 17474 ∧ 2 * 702 < 17474 := by
  norm_num

/-- Adjacent class pair sums. -/
theorem pair_sums :
    2524 + 3340 = 5864 ∧
    5612 + 728 = 6340 ∧
    4568 + 702 = 5270 ∧
    5864 + 6340 + 5270 = 17474 := by
  norm_num

/-- Missing/complement bounds per 100000. -/
theorem bounds_per_100000 :
    (292 : ℚ) / 100000 < 17474 / 5971968 ∧
    (17474 : ℚ) / 5971968 < 293 / 100000 ∧
    (99707 : ℚ) / 100000 < 5954494 / 5971968 ∧
    (5954494 : ℚ) / 5971968 < 99708 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 9 and mod 27 images. -/
theorem template_map_mod9 (y : ℕ) : (1 + 729 * y) % 9 = 1 := by omega

theorem template_map_mod27 (y : ℕ) : (1 + 729 * y) % 27 = 1 := by omega

/-- Modulus quotients. -/
theorem modulus_quotients :
    5971968 / 9 = 663552 ∧ 5971968 / 27 = 221184 ∧ 5971968 / 81 = 73728 := by
  norm_num

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2524 + 3340 + 5612 + 728 + 4568 + 702) :
    missing = 17474 ∧ 2 * missing < 5971968 ∧
    (missing : ℚ) / 5971968 < 293 / 100000 := by
  have h1 : missing = 17474 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche59AuditThird
