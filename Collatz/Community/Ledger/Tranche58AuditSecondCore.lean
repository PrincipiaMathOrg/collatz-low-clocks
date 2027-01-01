import Collatz.Community.Ledger.Tranche58AuditCore

namespace Tranche58AuditSecond

/- Second audit slice for tranche-58 (lean-d468ad5cf22c), building on
the landed `Tranche58AuditCore`. Disclosure: the critic steer parks
this part (tranche density cover, not a chain to an open step); it is
claimed under the pool-exhaustion staged-remainder steer. Template
validity on residue classes, the 202-template cover, and the state
file contents remain explicit unproved inputs. -/

/-- The modulus factors as `L = 2^13 * 3^6`, and `36 ∣ L` with
quotient `165888`, so mod-36 classes lift uniformly to mod `L`. -/
theorem modulus_factor : 5971968 = 2 ^ 13 * 3 ^ 6 ∧ 5971968 / 36 = 165888 := by
  norm_num

/-- Missing lifts grouped by residue mod 9: classes 2 and 11 give
`5903`, class 14 gives `5635`, classes 25 and 34 give `1430`, and
class 26 gives `4622`; these regroup to the total `17590`. -/
theorem mod9_grouping :
    2563 + 3340 = 5903 ∧ 728 + 702 = 1430 ∧
    5903 + 5635 + 1430 + 4622 = 17590 := by
  norm_num

/-- Even-residue classes carry `13522` of the missing lifts and
odd-residue classes `4068`. -/
theorem parity_split : 2563 + 5635 + 4622 + 702 = 13522 ∧
    3340 + 728 = 4068 ∧ 13522 + 4068 = 17590 := by
  norm_num

/-- No single mod-36 class carries a third of the missing lifts:
the largest class count `5635` satisfies `3 * 5635 < 17590`, and
every class count is below `17590 / 3` in exact form. -/
theorem largest_class_below_third :
    3 * 5635 < 17590 ∧ 3 * 4622 < 17590 ∧ 3 * 3340 < 17590 ∧
    3 * 2563 < 17590 ∧ 3 * 728 < 17590 ∧ 3 * 702 < 17590 := by
  norm_num

/-- Missing fraction over `L` is below `3 / 1000` and above
`29 / 10000`; equivalently the complement density lies strictly
between `997 / 1000` and `9971 / 10000`. -/
theorem missing_fraction_bounds :
    (29 : ℚ) / 10000 < 17590 / 5971968 ∧
    (17590 : ℚ) / 5971968 < 3 / 1000 ∧
    (997 : ℚ) / 1000 < 5954378 / 5971968 ∧
    (5954378 : ℚ) / 5971968 < 9971 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The template map `y ↦ 1 + 729 * y` modulo 36: since
`729 ≡ 9 [MOD 36]`, its image is contained in `{1, 10, 19, 28}`,
determined by `y % 4`. Validity on the stated residue classes is
the unproved input. -/
theorem template_map_mod36 (y : ℕ) :
    (1 + 729 * y) % 36 = 1 ∨ (1 + 729 * y) % 36 = 10 ∨
    (1 + 729 * y) % 36 = 19 ∨ (1 + 729 * y) % 36 = 28 := by
  omega

/-- Conditional package: if a set of lifts mod `L` has exactly the
stated mod-36 missing counts (the unproved identification), then its
missing total is `17590` and its complement count is `5954378`. -/
theorem package_of_counts {missing : ℕ}
    (h : missing = 2563 + 3340 + 5635 + 728 + 4622 + 702) :
    missing = 17590 ∧ 5971968 - missing = 5954378 ∧
    (missing : ℚ) / 5971968 < 3 / 1000 := by
  have h1 : missing = 17590 := by omega
  refine ⟨h1, by omega, by rw [h1]; norm_num⟩

end Tranche58AuditSecond
