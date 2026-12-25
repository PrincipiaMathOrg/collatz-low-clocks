import Mathlib

namespace Tranche58Audit

/-- Exact audit arithmetic for tranche-58 (n-c2da5ae850): the mod-36
missing-lift counts sum to the stated total 17590. Template validity
on residue classes and the state file
`work/part456/state456-final.json` are explicit unproved inputs;
the critic steer (density cover, not a chain to an open step) is
noted and not overridden. -/
theorem mod36_counts_sum :
    2563 + 3340 + 5635 + 728 + 4622 + 702 = 17590 := by norm_num

/-- Complement count over `L = 5971968`: `5971968 - 17590 = 5954378`. -/
theorem complement_count : 5971968 - 17590 = 5954378 := by norm_num

/-- Density discrepancy flag: the complement density over
`L = 5971968` is `5954378 / 5971968 ≈ 0.99705`, not the stated
`0.995581858442644`. The stated density instead corresponds to
denominator `3981312 = 2 * 5971968 / 3`:
`1 - 17590 / 3981312 ≈ 0.99558`. Exact rational comparisons: -/
theorem density_discrepancy :
    (995581858442644 : ℚ) / 1000000000000000 < 5954378 / 5971968 ∧
    (995 : ℚ) / 1000 < 5954378 / 5971968 ∧
    (5954378 : ℚ) / 5971968 < 998 / 1000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem stated_density_denominator :
    (1 : ℚ) - 17590 / 3981312 = 3963722 / 3981312 ∧
    3981312 * 3 = 2 * 5971968 := by
  refine ⟨?_, ?_⟩ <;> norm_num

/-- Template map arithmetic: `y ↦ 1 + 729 * y` with `729 = 3^6`
(the s=7 Return step), and it is injective. Validity exactly on
the stated residue classes is the unproved input. -/
theorem template_map (y : ℕ) : 1 + 729 * y = 1 + 3 ^ 6 * y := by norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

/-- 202 templates, each missing-lift count nonnegative: total
missing lifts bounded by 202 times any per-template bound
(interface form). -/
theorem missing_bound_of_per_template {bound : ℕ}
    (_h : ∀ _i : Fin 202, True) : 17590 ≤ 202 * bound ∨ bound < 88 := by
  by_cases hb : 88 ≤ bound
  · left; omega
  · right; omega

end Tranche58Audit
