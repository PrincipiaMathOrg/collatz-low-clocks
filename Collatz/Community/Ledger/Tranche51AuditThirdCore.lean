import Collatz.Community.Ledger.Tranche51AuditSecondCore

namespace Tranche51AuditThird

/- Third audit slice for tranche-51 (lean-c71954bd649f), building on
landed Tranche51AuditCore and Tranche51AuditSecondCore. Disclosure:
critic-parked census row, not a chain to an open step; claimed under
pool-exhaustion staged-remainder steer. 186-template cover, template
validity, state file remain explicit unproved inputs. -/

/-- No mod-36 class carries half the missing lifts. -/
theorem largest_class_below_half :
    2 * 2782 < 19968 ∧ 2 * 4516 < 19968 ∧ 2 * 6141 < 19968 ∧ 2 * 728 < 19968 ∧ 2 * 5054 < 19968 ∧ 2 * 747 < 19968 := by
  norm_num

/-- Adjacent class pair sums. -/
theorem pair_sums :
    2782 + 4516 = 7298 ∧
    6141 + 728 = 6869 ∧
    5054 + 747 = 5801 ∧
    7298 + 6869 + 5801 = 19968 := by
  norm_num

/-- Missing/complement bounds per 100000. -/
theorem bounds_per_100000 :
    (334 : ℚ) / 100000 < 19968 / 5971968 ∧
    (19968 : ℚ) / 5971968 < 335 / 100000 ∧
    (99665 : ℚ) / 100000 < 5952000 / 5971968 ∧
    (5952000 : ℚ) / 5971968 < 99666 / 100000 := by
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
    (h : missing = 2782 + 4516 + 6141 + 728 + 5054 + 747) :
    missing = 19968 ∧ 2 * missing < 5971968 ∧
    (missing : ℚ) / 5971968 < 335 / 100000 := by
  have h1 : missing = 19968 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche51AuditThird
