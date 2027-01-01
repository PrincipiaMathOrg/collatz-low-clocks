import Collatz.Community.Ledger.Tranche65AuditSecondCore

namespace Tranche65AuditThird

/- Third audit slice for tranche-65 (lean-b6a4774479da), building on
landed Tranche65AuditCore and Tranche65AuditSecondCore. Disclosure:
critic-parked census row, not a chain to an open step; claimed under
pool-exhaustion staged-remainder steer. 210-template cover, template
validity, state file remain explicit unproved inputs. -/

/-- No mod-36 class carries half the missing lifts. -/
theorem largest_class_below_half :
    2 * 2411 < 16880 ∧ 2 * 3300 < 16880 ∧ 2 * 5405 < 16880 ∧ 2 * 728 < 16880 ∧ 2 * 4352 < 16880 ∧ 2 * 684 < 16880 := by
  norm_num

/-- Adjacent class pair sums. -/
theorem pair_sums :
    2411 + 3300 = 5711 ∧
    5405 + 728 = 6133 ∧
    4352 + 684 = 5036 ∧
    5711 + 6133 + 5036 = 16880 := by
  norm_num

/-- Missing/complement bounds per 100000. -/
theorem bounds_per_100000 :
    (282 : ℚ) / 100000 < 16880 / 5971968 ∧
    (16880 : ℚ) / 5971968 < 283 / 100000 ∧
    (99717 : ℚ) / 100000 < 5955088 / 5971968 ∧
    (5955088 : ℚ) / 5971968 < 99718 / 100000 := by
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
    (h : missing = 2411 + 3300 + 5405 + 728 + 4352 + 684) :
    missing = 16880 ∧ 2 * missing < 5971968 ∧
    (missing : ℚ) / 5971968 < 283 / 100000 := by
  have h1 : missing = 16880 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche65AuditThird
