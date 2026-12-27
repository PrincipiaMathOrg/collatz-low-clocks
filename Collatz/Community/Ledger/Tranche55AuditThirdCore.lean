import Collatz.Community.Ledger.Tranche55AuditSecondCore

namespace Tranche55AuditThird

/- Third audit slice for tranche-55 (lean-1c72f8738ed3), building on
landed Tranche55AuditCore and Tranche55AuditSecondCore. Disclosure:
critic-parked census row, not a chain to an open step; claimed under
pool-exhaustion staged-remainder steer. 199-template cover, template
validity, state file remain explicit unproved inputs. -/

/-- No mod-36 class carries half the missing lifts. -/
theorem largest_class_below_half :
    2 * 2649 < 18840 ∧ 2 * 4332 < 18840 ∧ 2 * 5681 < 18840 ∧ 2 * 728 < 18840 ∧ 2 * 4730 < 18840 ∧ 2 * 720 < 18840 := by
  norm_num

/-- Adjacent class pair sums. -/
theorem pair_sums :
    2649 + 4332 = 6981 ∧
    5681 + 728 = 6409 ∧
    4730 + 720 = 5450 ∧
    6981 + 6409 + 5450 = 18840 := by
  norm_num

/-- Missing/complement bounds per 100000. -/
theorem bounds_per_100000 :
    (315 : ℚ) / 100000 < 18840 / 5971968 ∧
    (18840 : ℚ) / 5971968 < 316 / 100000 ∧
    (99684 : ℚ) / 100000 < 5953128 / 5971968 ∧
    (5953128 : ℚ) / 5971968 < 99685 / 100000 := by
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
    (h : missing = 2649 + 4332 + 5681 + 728 + 4730 + 720) :
    missing = 18840 ∧ 2 * missing < 5971968 ∧
    (missing : ℚ) / 5971968 < 316 / 100000 := by
  have h1 : missing = 18840 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche55AuditThird
