import Mathlib

namespace CollatzConjecture.OldOwnerMenuExclusion197

open Finset

/-- Spine equation in rearranged form. -/
theorem spine_rearranged {X w : ℤ} {h : ℕ}
    (hspine : 243 * X - 197 = (2 : ℤ) ^ h * w) :
    243 * X = 197 + (2 : ℤ) ^ h * w := by
  omega

/-- Finite old-menu exhaustion: if all `350` donors non-match at every
height `h ≥ 206`, no old-menu donor matches in that height range.
The donor non-match certificate is an explicit hypothesis. -/
theorem menu_excluded {donor : Type*}
    (donors : Finset donor)
    (hcard : donors.card = 350)
    (matchAt : donor → ℕ → Prop)
    (hnonmatch : ∀ d ∈ donors, ∀ h, 206 ≤ h → ¬ matchAt d h) :
    ¬ ∃ d ∈ donors, ∃ h, 206 ≤ h ∧ matchAt d h := by
  rintro ⟨d, hd, h, hh, hmatch⟩
  exact hnonmatch d hd h hh hmatch

/-- Three directed-gate arms cannot rescue a menu match if each arm is
separately excluded. Arm exclusion is an explicit hypothesis. -/
theorem three_arms_excluded {arm : Type*}
    (arms : Finset arm)
    (hcard : arms.card = 3)
    (succeeds : arm → Prop)
    (hfail : ∀ a ∈ arms, ¬ succeeds a) :
    ¬ ∃ a ∈ arms, succeeds a := by
  rintro ⟨a, ha, hs⟩
  exact hfail a ha hs

/-- Certificate phase count from the Agent chat advice, exact. -/
theorem phase_count : 33792 = 96 * 352 := by norm_num

/-- Height threshold separation: the portable exclusion range
`h ≥ 206` is strictly above the centred-height range starting at
`28`, leaving the intermediate heights to other arguments. -/
theorem height_ranges_disjoint {h : ℕ}
    (h206 : 206 ≤ h) :
    28 ≤ h ∧ 178 ≤ h - 28 := by
  omega

end CollatzConjecture.OldOwnerMenuExclusion197
