import Collatz.Community.Ledger.Tranche43AuditCore

namespace Tranche43AuditSecond

/- Second audit slice for tranche-43 (lean-a1337502100b), building on the
landed Tranche43AuditCore. Disclosure: bypass/critic steer parks
this part (tranche templates are census rows, not a link to an open
step); claimed under pool-exhaustion staged-remainder steer.
146-template cover, template validity, state file remain
explicit unproved inputs. -/

/-- Modulus factorisation and uniform mod-36 lift quotient. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing counts regrouped by residue mod 9. -/
theorem mod9_grouping :
    3708 + 5100 = 8808 ∧ 800 + 837 = 1637 ∧
    8808 + 7659 + 1637 + 6696 = 24800 := by
  norm_num

/-- Even/odd residue split of missing lifts. -/
theorem parity_split : 3708 + 7659 + 6696 + 837 = 18900 ∧
    5100 + 800 = 5900 ∧ 18900 + 5900 = 24800 := by
  norm_num

/-- No mod-36 class carries a third of the missing lifts. -/
theorem largest_class_below_third :
    3 * 3708 < 24800 ∧ 3 * 5100 < 24800 ∧ 3 * 7659 < 24800 ∧ 3 * 800 < 24800 ∧ 3 * 6696 < 24800 ∧ 3 * 837 < 24800 := by
  norm_num

/-- Missing fraction and complement density bounds per 10000. -/
theorem missing_fraction_bounds :
    (41 : ℚ) / 10000 < 24800 / 5971968 ∧
    (24800 : ℚ) / 5971968 < 42 / 10000 ∧
    (9958 : ℚ) / 10000 < 5947168 / 5971968 ∧
    (5947168 : ℚ) / 5971968 < 9959 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Template map mod 36 image. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package from stated counts (identification unproved). -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 3708 + 5100 + 7659 + 800 + 6696 + 837) :
    missing = 24800 ∧ 5971968 - missing = 5947168 ∧
    (missing : ℚ) / 5971968 < 42 / 10000 := by
  have h1 : missing = 24800 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche43AuditSecond
