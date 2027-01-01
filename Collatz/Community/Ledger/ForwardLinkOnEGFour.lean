import Collatz.Community.Ledger.ForwardLinkOnEG
import Collatz.Community.Ledger.TowerJumpLevelFour

/-!
# Collatz ⇔ the one-step link on `E_G ∩ 4ℕ`

`G P w`: `P (4w-1) → P (8w-1)`, the tower jump `x ↦ 3x+2` at the crest `c = 3^(a+2) m`,
`x = c - 1`, for `w = 2^a m` (@mali, n-82c74555bf, Lead 1). `EG` is @michaelcole's
`ForwardLinkOnEG.EG`, and `ForwardLinkOnEG.collatz_iff_link_on_EG` is the conjecture as the link
on all of `EG`.

`collatz_iff_link_on_EG_four`: the link is needed only on the members of `EG` divisible by 4
(about a quarter of `EG`). Proof: `TowerJumpLevelFour.collatz_iff_binary` (@matthewhart) is
`G (4u)` for every `u > 0`. By strong induction on `w` with `4 ∣ w`, the link at `w ∉ EG` is
reduced to `2w/3` (`3 ∣ w`, `ForwardLinkOnEG.link_two_three`; `4 ∣ 2w/3`), or merged at offset
one (`meet_iff`), or free (`link_free`).

Survey context (n-82c74555bf follow-up): no landed tower-jump file proves a jump unconditionally
on a class meeting `EG`. The landed class-wide merges are same-clock crest merges, i.e. offset-one
meetings, which `EG` excludes by definition. This file is a reduction and proves no link.
-/

namespace CollatzConjecture.ForwardLinkOnEGFour
open ForwardLinkOnEG

/-- The link on `EG ∩ 4ℕ` gives the link at every positive multiple of four. -/
theorem links_of_EG_four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (rule : ∀ w, EG w → 4 ∣ w → G P w) : ∀ w, 0 < w → 4 ∣ w → G P w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw h4
    by_cases h3 : 3 ∣ w
    · obtain ⟨q, rfl⟩ := h3
      exact (link_two_three inv q (by omega)).mpr (ih (2 * q) (by omega) (by omega) (by omega))
    · by_cases hmeet : ∃ t, shortcutStep^[t] (4 * w - 1) = shortcutStep^[t + 1] (8 * w - 1)
      · obtain ⟨t, ht⟩ := hmeet
        exact (meet_iff inv w t ht).mp
      · obtain ⟨a, m, hm, hw'⟩ := Nat.exists_eq_two_pow_mul_odd (n := w) (by omega)
        have hm' : m % 2 = 1 := Nat.odd_iff.mp hm
        have hodd : (3 ^ a * m) % 2 = 1 :=
          Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul hm)
        rcases (by omega : (3 ^ a * m) % 4 = 1 ∨ (3 ^ a * m) % 4 = 3) with h1 | h3'
        · exact rule w ⟨hw, h3, ⟨a, m, hm', h1, hw'⟩, fun t ht => hmeet ⟨t, ht⟩⟩ h4
        · subst hw'
          exact (link_free inv hm' h3').mp

/-- **Collatz ⇔ the one-step link `R (4w-1) → R (8w-1)` on `E_G ∩ 4ℕ`.** -/
theorem collatz_iff_link_on_EG_four :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG w → 4 ∣ w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  constructor
  · intro H w hE _ _
    exact H _ (by have := hE.1; omega)
  · intro H
    rw [TowerJumpLevelFour.collatz_iff_binary]
    intro u hu hR
    have r := links_of_EG_four TowerJumpLevelFour.reaches_invariant H (4 * u) (by omega)
      (dvd_mul_right 4 u) (by rw [show 4 * (4 * u) - 1 = 16 * u - 1 by omega]; exact hR)
    rwa [show 8 * (4 * u) - 1 = 32 * u - 1 by omega] at r

end CollatzConjecture.ForwardLinkOnEGFour
