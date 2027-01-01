import Collatz.Community.Ledger.MulPowLink
import Collatz.Community.Ledger.CrestClassThin

/-!
# Certificates prove the label-free link statement

A valid `CrestClassSuffices` tree for the crest class `2 * 4^e + 1 (mod 4^(e+1))` proves
`Λ_e : ∀ n > 0, Link e 1 n` (`link_all_of_certificate`), because the tree works for every
shortcut-invariant label and `MulPowLink.mulPow_universal_iff_link` turns that into links.
With the landed trees of `CrestClassThin` this gives `Λ_2` and `Λ_3` (`link_two_all`,
`link_three_all`); `Λ_1` is `MulPowLink.link_one_all`.
-/

namespace CollatzConjecture.MulPowLink

open TowerJumpIsCollatz CrestClassSuffices CrestMulPow CrestClassThin

/-- **A valid tree for the level-`e` crest class proves `Λ_e`.** -/
theorem link_all_of_certificate (e : ℕ) (he : 1 ≤ e) {M r : ℕ} (hM : M = 4 ^ (e + 1))
    (hr : r = 2 * 4 ^ e + 1) (tr : Tree) (cert : validTree M [r] tr 1 3 = true) :
    ∀ n, 0 < n → Link e 1 n := by
  subst hM hr
  refine (mulPow_universal_iff_link e).mp ?_
  intro P hp h1 hMP n hn
  exact label_of_certificate hp tr cert ((crestJumpOn_iff_mulPow hp e he).mpr hMP) h1 n hn

/-- **`Λ_2`.** -/
theorem link_two_all (n : ℕ) (hn : 0 < n) : Link 2 1 n :=
  link_all_of_certificate 2 (by norm_num) (by norm_num) (by norm_num) certC64r33
    certC64r33_valid n hn

/-- **`Λ_3`.** -/
theorem link_three_all (n : ℕ) (hn : 0 < n) : Link 3 1 n :=
  link_all_of_certificate 3 (by norm_num) (by norm_num) (by norm_num) certC256r129
    certC256r129_valid n hn

/-- For `e = 1, 2, 3`: Collatz is equivalent to `MulPow e ReachesOne` alone. -/
theorem collatz_iff_mulPow_of_link {e : ℕ} (hL : ∀ n, 0 < n → Link e 1 n) :
    (∀ n, 0 < n → ReachesOne n) ↔ MulPow e ReachesOne :=
  (collatz_iff_mulPow_and_link e).trans ⟨fun h => h.1, fun h => ⟨h, hL⟩⟩

end CollatzConjecture.MulPowLink
