import Mathlib
import Collatz.Community.Ledger.UnequalClockRigidity
import Collatz.Community.Ledger.UnequalClockUpperArm
import Collatz.Community.Ledger.UnequalClockSize

/-!
# Unbounded halving family: the package of §1, §3 and §4 of n-4ee0ace044

For `h ≥ 75`, `w > 0` and `v = 2^h w ≡ 2 (mod 3)`, take the least clock `r`. Then
`r < h` (`UnequalClockSize`), and the upper arm from `(16v-5)/3` reaches `X/2^r` after
`h+4+r` steps whenever `2^r ∣ X` (`UnequalClockUpperArm.upper_arm`). Every start on the
grid `d x = A w + c` (`d` odd, `|c| ≤ d`, `7 d 3^r < w`) that meets the upper arm by clock
`≤ r` has `x + 1 = 2^a 3^b w` with `a + b ∈ {E-1, E}`, and so `x + 1 ≥ 2v`. No hypothesis
on `r` is left.
-/

namespace CollatzConjecture.UnequalClockPackage

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockUpperArm
  CollatzConjecture.UnequalClockSize

theorem not_three_dvd {h w : ℕ} (hv : 2 ^ h * w % 3 = 2) : ¬ 3 ∣ w := by
  rintro ⟨k, rfl⟩
  have : 2 ^ h * (3 * k) % 3 = 0 := by
    rw [show 2 ^ h * (3 * k) = 3 * (2 ^ h * k) by ring]; simp
  omega

theorem package {h w : ℕ} (hh : 75 ≤ h) (hw : 0 < w) (hv : 2 ^ h * w % 3 = 2) :
    ∃ r, r < h ∧ 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r) ∧
      2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h) ∧
      (2 ^ r ∣ 3 ^ (h + 2) * w - 1 →
        T^[h + 4 + r] ((16 * (2 ^ h * w) - 5) / 3) = (3 ^ (h + 2) * w - 1) / 2 ^ r) ∧
      ∀ (d i x : ℕ) (A c : ℤ), d % 2 = 1 → 7 * d * 3 ^ r < w →
        (d : ℤ) * x = A * w + c → |c| ≤ d → i ≤ r →
        (T^[i] x + 2 = 2 ^ (h + 3) * w ∨
          3 * T^[i] x + 5 = 2 ^ (h + 4) * w ∨
          (∃ t ≤ h + 2, T^[i] x + 1 = 2 ^ (h + 2 - t) * 3 ^ t * w) ∨
          (∃ l ≤ r, 2 ^ l * T^[i] x + 1 = 3 ^ (h + 2) * w)) →
        (∃ a b : ℕ, x + 1 = 2 ^ a * 3 ^ b * w ∧ (a + b + 1 = h + 2 ∨ a + b = h + 2)) ∧
        2 ^ (h + 1) * w ≤ x + 1 := by
  obtain ⟨r, hr, hmin, hrh⟩ := least_clock h hh
  have h3 := not_three_dvd hv
  refine ⟨r, hrh, hr, hmin, fun hd => upper_arm hw hv hd, ?_⟩
  intro d i x A c hd hwd hg hc hi harm
  exact ⟨rigidity hr hrh hd hwd h3 hg hc hi harm, meeting_ge hr hrh hd hwd h3 hg hc hi harm⟩

end CollatzConjecture.UnequalClockPackage
