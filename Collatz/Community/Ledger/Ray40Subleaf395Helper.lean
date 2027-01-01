import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314TwoSidedMatching

/-! # Ray 40 subleaf `m = 395 + 512u`: the ray-24 helper `H`

Data note n-71b600ae1b (source tcejvan19). On the subleaf, with
`B u`, `E u`, `H u` as below:

1. `H u` is the ray-24 direct image at `809107 + 2^20 u`, hence `Shield` for
   `CheapSix` (`Row314CarrySixShield.direct`);
2. lower contact `T^54 (H u) = T^50 (B u)`, middle contact
   `T^25 (9 H u - 1) = T^22 (E u)`, upper contact `T^31 (9 E u - 1) = T^30 (9 B u - 1)`;
3. `H u % 576 = 82` and `0 < H u < B u`;
4. `matched`: under the explicit rank hypotheses `W (H u) < W (B u)` and
   `W (E u) < W (B u)`, `Row314TwoSidedMatching.two_sided` gives
   `P (B u) ↔ P (9 B u - 1)`. The rank hypotheses stay unproved links.
-/

namespace CollatzConjecture.Ray40Subleaf395Helper

open Function

abbrev B (u : ℕ) : ℕ := 17100066811354050322 + 22161087866383368192 * u
abbrev E (u : ℕ) : ℕ := 3800014846967566738 + 4924686192529637376 * u
abbrev H (u : ℕ) : ℕ := 1125930325027427218 + 1459166279268040704 * u

/-- An affine tail on `c + 2^j * K * u`. -/
theorem tail {j c K a b : ℕ} (h1 : shortcutStep^[j] c = a)
    (hs : shortcutSlope j c * K = b) (u : ℕ) :
    shortcutStep^[j] (c + 2 ^ j * K * u) = a + b * u := by
  rw [mul_assoc, shortcutIterate_add_pow, h1, ← mul_assoc, hs]

theorem H_eq (u : ℕ) : H u = 1779342873490 + 1391569403904 * (809107 + 1048576 * u) := by
  simp only [H]; ring

theorem direct (u : ℕ) : Row314RepriceLower.DirectImages (H u) := by
  rw [H_eq]; exact .ray24 _

theorem shield (u : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (H u) :=
  Row314CarrySixShield.direct (direct u)

theorem lower_H (u : ℕ) : shortcutStep^[54] (H u) = 52956968778062 + 68630377364883 * u := by
  rw [show H u = 1125930325027427218 + 2 ^ 54 * 81 * u by simp only [H]; ring]
  exact tail (by decide +kernel) (by decide +kernel) u

theorem lower_B (u : ℕ) : shortcutStep^[50] (B u) = 52956968778062 + 68630377364883 * u := by
  rw [show B u = 17100066811354050322 + 2 ^ 50 * 19683 * u by simp only [B]; ring]
  exact tail (by decide +kernel) (by decide +kernel) u

theorem middle_H (u : ℕ) :
    shortcutStep^[25] (9 * H u - 1) = 160494143985691922 + 207994791256915968 * u := by
  rw [show 9 * H u - 1 = 10133372925246844961 + 2 ^ 25 * 391378894848 * u by
    simp only [H]; omega]
  exact tail (by decide +kernel) (by decide +kernel) u

theorem middle_E (u : ℕ) :
    shortcutStep^[22] (E u) = 160494143985691922 + 207994791256915968 * u := by
  rw [show E u = 3800014846967566738 + 2 ^ 22 * 1174136684544 * u by simp only [E]; ring]
  exact tail (by decide +kernel) (by decide +kernel) u

theorem upper_E (u : ℕ) :
    shortcutStep^[31] (9 * E u - 1) = 76172025368209250 + 98716277881700352 * u := by
  rw [show 9 * E u - 1 = 34200133622708100641 + 2 ^ 31 * 20639121408 * u by
    simp only [E]; omega]
  exact tail (by decide +kernel) (by decide +kernel) u

theorem upper_B (u : ℕ) :
    shortcutStep^[30] (9 * B u - 1) = 76172025368209250 + 98716277881700352 * u := by
  rw [show 9 * B u - 1 = 153900601302186452897 + 2 ^ 30 * 185752092672 * u by
    simp only [B]; omega]
  exact tail (by decide +kernel) (by decide +kernel) u

theorem H_mod (u : ℕ) : H u % 576 = 82 := by simp only [H]; omega

theorem H_pos (u : ℕ) : 0 < H u := by simp only [H]; omega

theorem H_lt (u : ℕ) : H u < B u := by simp only [H, B]; omega

/-- Two-sided matching on the subleaf, under explicit rank hypotheses. -/
theorem matched {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (rankH : W (H u) < W (B u)) (rankE : W (E u) < W (B u))
    (below : TriplingAgreementBelowWith W P (B u)) : P (B u) ↔ P (9 * B u - 1) :=
  Row314TwoSidedMatching.two_sided inv ⟨50, 54, (lower_B u).trans (lower_H u).symm⟩
    ⟨25, 22, (middle_H u).trans (middle_E u).symm⟩
    ⟨31, 30, (upper_E u).trans (upper_B u).symm⟩
    ⟨H_pos u, by simp only [H]; omega, rankH⟩
    ⟨by simp only [E]; omega, by simp only [E]; omega, rankE⟩ below

end CollatzConjecture.Ray40Subleaf395Helper
