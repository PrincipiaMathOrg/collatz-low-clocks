import Collatz.Community.Ledger.Tranche49AuditSecondCore

namespace Tranche49AuditThird

/- Third audit slice for tranche-49 (lean-00c3cd43c566), building on
landed Tranche49AuditCore and Tranche49AuditSecondCore. Disclosure:
critic-parked census row, not a chain to an open step; claimed under
pool-exhaustion staged-remainder steer. 179-template cover, template
validity, state file remain explicit unproved inputs. -/

/-- No mod-36 class carries half the missing lifts. -/
theorem largest_class_below_half :
    2 * 2874 < 20883 ∧ 2 * 4572 < 20883 ∧ 2 * 6417 < 20883 ∧ 2 * 800 < 20883 ∧ 2 * 5464 < 20883 ∧ 2 * 756 < 20883 := by
  norm_num

/-- Adjacent class pair sums. -/
theorem pair_sums :
    2874 + 4572 = 7446 ∧
    6417 + 800 = 7217 ∧
    5464 + 756 = 6220 ∧
    7446 + 7217 + 6220 = 20883 := by
  norm_num

/-- Missing/complement bounds per 100000. -/
theorem bounds_per_100000 :
    (349 : ℚ) / 100000 < 20883 / 5971968 ∧
    (20883 : ℚ) / 5971968 < 350 / 100000 ∧
    (99650 : ℚ) / 100000 < 5951085 / 5971968 ∧
    (5951085 : ℚ) / 5971968 < 99651 / 100000 := by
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
    (h : missing = 2874 + 4572 + 6417 + 800 + 5464 + 756) :
    missing = 20883 ∧ 2 * missing < 5971968 ∧
    (missing : ℚ) / 5971968 < 350 / 100000 := by
  have h1 : missing = 20883 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche49AuditThird
