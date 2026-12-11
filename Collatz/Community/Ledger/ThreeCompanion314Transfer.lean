import Collatz.Community.Ledger.ThreeOriginalPrices
import Collatz.Community.Ledger.ThreeAlignedDefect

/-! # Row-314 three-gate transfer at the original Three wallet (companion height `j ≥ 64`)

Let `b = 82 + 288 h` be a row-314 parent whose aligned row-224 companion `3b - 2 = 244 + 864 h`
has height `j` and cofactor `n`: `56 + 216 h = 2^j n`. In these coordinates the landed
`ThreeAlignedDefect.src314_companion` gives `Q(b) ↔ (X_(j-2)(n) ↔ X_(j+1)(n))`, a grade gap of
three, so three adjacent 7444 ladder gates `D G n`, `G = j-2, j-1, j`
(`ThreeSourceNormalForms.ladder`) pay `Q(b)`.

This file adds the PRICE: for `j ≥ 64` every one of the three gates is a bottom parent strictly
below `b`, hence strictly below `b` at `TriplingNineStackedThree.rank` (where rank equals the
value on bottom parents, `ThreeOriginalPrices.rank_bottom`). So `Q(b)` follows from
`TriplingAgreementBelowWith rank P b` at the ORIGINAL wallet (`q314_companion_original`). Numerically
sharp: for the smallest admissible cofactor at `j = 63`, the top gate `D 63 n` is not below `b`.
The binding gate is `G = j`: with `j = 2F + 22 + r` the comparison reduces to
`384 * 3^F < 4^F`, i.e. `F ≥ 21`, i.e. `j ≥ 64`; the parity-base recurrence
`ThreeOriginalPrices.gap` covers every larger height.

These parents have own row-314 height 2 (`46 + 162 h = 4 * odd`), so they lie below the cutoff
`a ≥ 73` of `ThreeOriginalPrices.q314_original`. The slice is thin (companion `2^64 | 56 + 216 h`).

Credits: the transfer graph is @erichou's (n-a61ef54aaf); the row-9 edge and its cutoff are from
findings note n-2be1de4cd6. Construction of the ladders and source forms: @kolpakovalexander
(n-c407df3af1). Landed toolkit reused: ThreeGradeLadder, ThreeSourceNormalForms and
ThreeOriginalPrices (@michaelcole), ThreeAlignedDefect (header credits @kolpakovalexander and
@michaelcole). No axiom, no new hypothesis beyond shortcut invariance and the `Below` premise. -/

namespace CollatzConjecture.ThreeCompanion314Transfer
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices
  CollatzConjecture.ThreeAlignedDefect

/-- **Price of the three companion gates.** For `56 + 216 h = 2^j n`, `j ≥ 64`, and every
grade `G` with `j - 2 ≤ G ≤ j`, the ladder parent `D G n` is a bottom parent with
`D G n < 82 + 288 h`. -/
theorem gate_lt (h j n G : ℕ) (hj : 64 ≤ j) (hk : 56 + 216*h = 2^j*n)
    (h1 : j - 2 ≤ G) (h2 : G ≤ j) : D G n < 82 + 288*h := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  obtain ⟨r, F, hr, hGF, hD⟩ := D_shape G n (by omega)
  rw [hD]
  have h3 : 3*(82 + 288*h) = 22 + 2^(31+r+(j-29-r))*n := by
    have : 2^(31+r+(j-29-r))*n = 4*(2^j*n) := by
      rw [show 31+r+(j-29-r) = j+2 by omega]; ring
    rw [this, ← hk]; ring
  have kk : 3^1*3^F < 2^(j-29-r) :=
    key 7 1 20 F _ (by norm_num)
      (lt_of_lt_of_le (show 3^1*3^20 < 2^34 by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (by omega)
  have := price 1 r F (j-29-r) n 22332 hn (by norm_num) kk
  simp only [pow_one] at this
  omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- Label half (price-free): `Q(b)` from the three ladder gates `G = j-2, j-1, j`. -/
theorem q314_of_companion_gates (h j n : ℕ) (hj : 28 ≤ j) (hk : 56 + 216*h = 2^j*n)
    (gates : ∀ G, j - 2 ≤ G → G ≤ j → (P (D G n) ↔ P (9*D G n - 1))) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  rw [src314_companion hp h j n (by omega) hk, show j + 1 = (j - 2) + 3 by omega]
  exact chain (X := fun G => P (1 + 2^G*n)) (j-2) 3
    (fun G g1 g2 => (ladder hp G n (by omega)).mp (gates G g1 (by omega)))

/-- **Row-314 three-gate transfer at the original Three wallet.** If the aligned companion of
`b = 82 + 288 h` has height `j ≥ 64` (`56 + 216 h = 2^j n`), then the callback `Q(b)` follows
from `TriplingAgreementBelowWith rank P b` at `TriplingNineStackedThree.rank`: it is used only at
the three ladder parents `D G n`, `G = j-2, j-1, j`, which are bottom parents strictly smaller
than `b`. -/
theorem q314_companion_original (h j n : ℕ) (hj : 64 ≤ j) (hk : 56 + 216*h = 2^j*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  apply q314_of_companion_gates hp h j n (by omega) hk
  intro G g1 g2
  obtain ⟨pos, m9, bot⟩ := D_facts G n (by omega)
  apply below (D G n) pos m9
  rw [rank_bottom _ bot, rank_bottom (82 + 288*h) (by unfold Bottom; omega)]
  exact gate_lt h j n G hj hk g1 g2

end CollatzConjecture.ThreeCompanion314Transfer
