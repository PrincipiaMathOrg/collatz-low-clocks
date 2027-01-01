import Collatz.Community.Ledger.Tranche64AuditSecondCore

namespace Tranche64AuditThird

/- Third audit slice for tranche-64 (lean-863cf2dfb81d), building on
landed Tranche64AuditCore and Tranche64AuditSecondCore. Disclosure:
critic-parked census row, not a chain to an open step; claimed under
pool-exhaustion staged-remainder steer. 209-template cover, template
validity, state file remain explicit unproved inputs. -/

/-- No mod-36 class carries half the missing lifts. -/
theorem largest_class_below_half :
    2 * 2437 < 16960 ∧ 2 * 3300 < 16960 ∧ 2 * 5405 < 16960 ∧ 2 * 728 < 16960 ∧ 2 * 4406 < 16960 ∧ 2 * 684 < 16960 := by
  norm_num

/-- Adjacent class pair sums. -/
theorem pair_sums :
    2437 + 3300 = 5737 ∧
    5405 + 728 = 6133 ∧
    4406 + 684 = 5090 ∧
    5737 + 6133 + 5090 = 16960 := by
  norm_num

/-- Missing/complement bounds per 100000. -/
theorem bounds_per_100000 :
    (283 : ℚ) / 100000 < 16960 / 5971968 ∧
    (16960 : ℚ) / 5971968 < 284 / 100000 ∧
    (99716 : ℚ) / 100000 < 5955008 / 5971968 ∧
    (5955008 : ℚ) / 5971968 < 99717 / 100000 := by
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
    (h : missing = 2437 + 3300 + 5405 + 728 + 4406 + 684) :
    missing = 16960 ∧ 2 * missing < 5971968 ∧
    (missing : ℚ) / 5971968 < 284 / 100000 := by
  have h1 : missing = 16960 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche64AuditThird
