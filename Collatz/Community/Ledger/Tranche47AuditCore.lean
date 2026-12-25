import Collatz.Community.Ledger.GuardedB15MaskCore

namespace Tranche47Audit

/-- Exact audit of the tranche-47 band figures (n-62d32641df):
mod-36 missing counts sum to the stated 22111, complement over
`L = 5971968` is 5949857, exact density `5949857 / 5971968`
= 0.99629753541881, NOT the stated 0.994446303128215, which
equals `1 - (3 * 22111 / 2) / 5971968` (missing count scaled by
3/2, same pattern as tranches 43 and 58). The 166-template
cover and per-template validity remain unproved; per the critic
steer this is a census row, not a chain to an open step. -/
theorem counts_sum :
    3018 + 4668 + 7015 + 800 + 5800 + 810 = 22111 := by norm_num

theorem complement : 5971968 - 22111 = 5949857 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 5949857 / 5971968 ∧
    (5949857 : ℚ) / 5971968 < 1 ∧
    (1 : ℚ) - 22111 / 5971968 = 5949857 / 5971968 := by
  norm_num

/-- Stated density uses missing count scaled by 3/2:
`1 - (3 * 22111 / 2) / 5971968 < 5949857 / 5971968`. -/
theorem stated_density_scaled :
    (1 : ℚ) - (3 * 22111 / 2) / 5971968 < 5949857 / 5971968 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 22111) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 22111) ∧
    5971968 - 22111 = 5949857 :=
  ⟨hP, complement⟩

end Tranche47Audit
