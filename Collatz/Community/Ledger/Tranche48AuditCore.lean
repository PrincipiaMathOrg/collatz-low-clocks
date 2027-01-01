import Collatz.Community.Ledger.GuardedB15MaskCore

namespace Tranche48Audit

/-- Exact audit of the tranche-48 band figures (n-4cec12fa5f):
mod-36 missing counts sum to the stated 21635, complement over
`L = 5971968` is 5950333, exact density `5950333 / 5971968`
= 0.9963772411372599, NOT the stated 0.9945658617058899, which
equals `1 - (3 * 21635 / 2) / 5971968` (missing count scaled by
3/2, same pattern as tranches 43 and 58). The 171-template
cover and per-template validity remain unproved; per the critic
steer this is a census row, not a chain to an open step. -/
theorem counts_sum :
    2944 + 4668 + 6808 + 800 + 5632 + 783 = 21635 := by norm_num

theorem complement : 5971968 - 21635 = 5950333 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 5950333 / 5971968 ∧
    (5950333 : ℚ) / 5971968 < 1 ∧
    (1 : ℚ) - 21635 / 5971968 = 5950333 / 5971968 := by
  norm_num

/-- Stated density uses missing count scaled by 3/2:
`1 - (3 * 21635 / 2) / 5971968 < 5950333 / 5971968`. -/
theorem stated_density_scaled :
    (1 : ℚ) - (3 * 21635 / 2) / 5971968 < 5950333 / 5971968 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 21635) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 21635) ∧
    5971968 - 21635 = 5950333 :=
  ⟨hP, complement⟩

end Tranche48Audit
