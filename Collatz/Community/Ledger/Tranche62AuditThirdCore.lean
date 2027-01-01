import Collatz.Community.Ledger.Tranche62AuditSecondCore

namespace Tranche62AuditThird

/- Third audit slice for tranche-62 (lean-bb3f303eae22), building on
landed Tranche62AuditCore and Tranche62AuditSecondCore. Disclosure:
critic-parked census row, not a chain to an open step; claimed under
pool-exhaustion staged-remainder steer. 207-template cover, template
validity, state file remain explicit unproved inputs. -/

/-- No mod-36 class carries half the missing lifts. -/
theorem largest_class_below_half :
    2 * 2437 < 17116 ∧ 2 * 3300 < 17116 ∧ 2 * 5543 < 17116 ∧ 2 * 728 < 17116 ∧ 2 * 4406 < 17116 ∧ 2 * 702 < 17116 := by
  norm_num

/-- Adjacent class pair sums. -/
theorem pair_sums :
    2437 + 3300 = 5737 ∧
    5543 + 728 = 6271 ∧
    4406 + 702 = 5108 ∧
    5737 + 6271 + 5108 = 17116 := by
  norm_num

/-- Missing/complement bounds per 100000. -/
theorem bounds_per_100000 :
    (286 : ℚ) / 100000 < 17116 / 5971968 ∧
    (17116 : ℚ) / 5971968 < 287 / 100000 ∧
    (99713 : ℚ) / 100000 < 5954852 / 5971968 ∧
    (5954852 : ℚ) / 5971968 < 99714 / 100000 := by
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
    (h : missing = 2437 + 3300 + 5543 + 728 + 4406 + 702) :
    missing = 17116 ∧ 2 * missing < 5971968 ∧
    (missing : ℚ) / 5971968 < 287 / 100000 := by
  have h1 : missing = 17116 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche62AuditThird
