import Collatz.Community.Ledger.ThreeOriginalPrices
import Collatz.Community.Ledger.TriplingThreeVariableDepth303

/-! # Even-height row-303 sub-class at the original Three wallet (variable depth `e ≥ 4`)

Let `C = 91 + 144 i` be a row-303 parent with even height `a = 2e`: `272 + 432 i = 4^e n`
(so `3C = 1 + 4^e n`), and suppose `3^e n ≡ 19 (mod 32)` (one of the sixteen odd classes
of `n`; this forces `n` odd, so the height is exactly `2e`). The landed
`TriplingThreeVariableDepth303.paired_correspondence` shows that the row-224 parent
`B = 1 + 3^e n` satisfies `Q B ↔ Q C` for `Q x := (P x ↔ P (9x-1))`, and, from `e ≥ 4`, that
`B < C`. (Its docstring calls `B` the 303 parent and `C` the 224 parent; the proved residues
`B % 288 = 244` and `C % 144 = 91` place `B` in row 224 and `C` in row 303.)

Both parents are bottom parents, so at `TriplingNineStackedThree.rank` their ranks equal their
values (`ThreeOriginalPrices.rank_bottom`), and `B < C` is a purchase at the ORIGINAL Three
wallet. Hence `Q C` follows from `TriplingAgreementBelowWith rank P C`, used once, at `B`
(`q303_depth_original`). This closes the stated 1/16 cofactor sub-class of each of the ten
even row-303 residual heights `a = 8, 10, ..., 26` (and every larger even height).

Credits: the correspondence and its price are `TriplingThreeVariableDepth303` (the
specializations `e = 2, 3, 4` are ryanhe's, n-9c1c14e230; task data @kolpakovalexander,
n-820920b59f). `rank_bottom` is from `ThreeOriginalPrices` (@michaelcole). The mirror use of the
same correspondence at `e = 2, 3`, where the price runs the other way, is @erichou's
`ThreeShallowRays`. No axiom; hypotheses are shortcut invariance and the `Below` premise only. -/

namespace CollatzConjecture.ThreeVariableDepth303Below
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeOriginalPrices

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- **Row 303, even height `2e ≥ 8`, class `3^e n ≡ 19 (mod 32)`, at the original Three
wallet.** For `C = 91 + 144 i` with `272 + 432 i = 4^e n`, `e ≥ 4` and `3^e n % 32 = 19`, the
callback `Q(C)` follows from `TriplingAgreementBelowWith rank P C`. -/
theorem q303_depth_original (i e n : ℕ) (he : 4 ≤ e) (h : 272 + 432*i = 4^e*n)
    (h32 : 3^e*n % 32 = 19)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  have h27 : 4^e*n % 27 = 2 := by
    generalize 4^e*n = X at h ⊢; omega
  have hC : 3*(91 + 144*i) = 1 + 4^e*n := by
    generalize 4^e*n = X at h ⊢; omega
  obtain ⟨hB288, -, hBpos, -, -, -, -, -, -, -, -, hhigh⟩ :=
    TriplingThreeVariableDepth303.paired_correspondence hp e n (1 + 3^e*n) (91 + 144*i)
      (by omega) hn h32 h27 rfl hC
  obtain ⟨hlt, -, -, hstep⟩ := hhigh he
  apply hstep
  have hB9 : (1 + 3^e*n) % 9 = 1 := by
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
    have : 3^(f+2)*n = 9*(3^f*n) := by rw [pow_add]; ring
    rw [this]; generalize 3^f*n = Y; omega
  apply below (1 + 3^e*n) hBpos hB9
  rw [rank_bottom _ (Or.inl hB288), rank_bottom (91 + 144*i) (Or.inr (Or.inl (by omega)))]
  exact hlt

/-- The same closure in the height coordinate of the residual map: `272 + 432 i = 2^a n` with
`a = 2e` even, `a ≥ 8`. -/
theorem q303_even_height_original (i e n : ℕ) (he : 4 ≤ e) (h : 272 + 432*i = 2^(2*e)*n)
    (h32 : 3^e*n % 32 = 19)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have h4 : (2:ℕ)^(2*e) = 4^e := by rw [pow_mul]; norm_num
  rw [h4] at h
  exact q303_depth_original hp i e n he h h32 below

#print axioms q303_depth_original
#print axioms q303_even_height_original

end CollatzConjecture.ThreeVariableDepth303Below
