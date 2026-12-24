import Collatz.Community.Ledger.AffineMergeChecker
import Collatz.Community.Ledger.Row314CertifiedBudgetRank
import Collatz.Community.Ledger.Row314PrepaidFrontier

/-! # Label matching for the helper `46+324q` (part lean-8c43b5dd35a4)

Source note n-b2c59b64f9. Fix a depth-15 prefix `q = q0 + 32768*r` of the buyer `B = 82+576q`.
Normalizing an affine form in `r` by forced shortcut steps (21 for `B`, 17 for `c = 46+324q`)
gives its endpoint label. `labelMatch q0` checks that the lower labels of `B` and `c` agree and the
upper labels of `9B-1` and `9c-1` agree; `labelMatchRev q0` checks the crossed arm order.

`supports`: on every prefix passing either check, for every weight `W` and every `r`, the price
hypothesis `W c < W B` gives `Supports W B (W B)`: the path is `B ~ c`, the paid comparison
`c ~ 9c-1`, then `9c-1 ~ 9B-1` (or its crossed version). The price inequality stays an explicit
hypothesis: it is the unproved rate bound of n-b2c59b64f9. `census`: exactly 3590 prefixes pass
the direct check and 21 the crossed one, so the statement covers every one of the note's 52
sampled prefixes. -/

namespace CollatzConjecture.Helper46LabelMatch
open AffineMergeChecker (Aff)
open Row314CertifiedBudgetRank (Supports)

/-- `n` forced shortcut steps of an affine form. -/
def norm : ℕ → Aff → Aff
  | 0, f => f
  | n + 1, f => norm n f.step

/-- Every one of the `n` steps sees an even slope. -/
def evenFuel : ℕ → Aff → Bool
  | 0, _ => true
  | n + 1, f => decide (f.s % 2 = 0) && evenFuel n f.step

theorem iterate_norm : ∀ (n : ℕ) (f : Aff), evenFuel n f = true → ∀ R,
    shortcutStep^[n] (f.eval R) = (norm n f).eval R
  | 0, _, _, _ => rfl
  | n + 1, f, h, R => by
    simp only [evenFuel, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply, f.eval_step h.1 R]
    exact iterate_norm n f.step h.2 R

theorem invariant_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x)
  | 0, _ => Iff.rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (invariant_iterate inv n _)

/-- Buyer `82+576q` on the prefix `q = q0+32768r`, as a form in `r`. -/
def buyerAt (q0 : ℕ) : Aff := ⟨82 + 576 * q0, 576 * 32768⟩

/-- Helper `46+324q` on the same prefix. -/
def helperAt (q0 : ℕ) : Aff := ⟨46 + 324 * q0, 324 * 32768⟩

/-- Both lower labels and both upper labels agree. -/
def labelMatch (q0 : ℕ) : Bool :=
  evenFuel 21 (buyerAt q0) && evenFuel 17 (helperAt q0) &&
  evenFuel 21 (buyerAt q0).nine && evenFuel 17 (helperAt q0).nine &&
  decide (norm 21 (buyerAt q0) = norm 17 (helperAt q0)) &&
  decide (norm 21 (buyerAt q0).nine = norm 17 (helperAt q0).nine)

/-- Crossed arms: buyer lower label is the helper upper label and conversely. -/
def labelMatchRev (q0 : ℕ) : Bool :=
  evenFuel 21 (buyerAt q0) && evenFuel 17 (helperAt q0) &&
  evenFuel 21 (buyerAt q0).nine && evenFuel 17 (helperAt q0).nine &&
  decide (norm 21 (buyerAt q0) = norm 17 (helperAt q0).nine) &&
  decide (norm 21 (buyerAt q0).nine = norm 17 (helperAt q0))

theorem buyer_eval (q0 r : ℕ) : (buyerAt q0).eval r = 82 + 576 * (q0 + 32768 * r) := by
  simp only [Aff.eval, buyerAt]; ring

theorem helper_eval (q0 r : ℕ) : (helperAt q0).eval r = 46 + 324 * (q0 + 32768 * r) := by
  simp only [Aff.eval, helperAt]; ring

theorem buyer_nine (q0 r : ℕ) :
    (buyerAt q0).nine.eval r = 9 * (82 + 576 * (q0 + 32768 * r)) - 1 := by
  rw [Aff.eval_nine _ (by show 1 ≤ 82 + 576 * q0; omega), buyer_eval]

theorem helper_nine (q0 r : ℕ) :
    (helperAt q0).nine.eval r = 9 * (46 + 324 * (q0 + 32768 * r)) - 1 := by
  rw [Aff.eval_nine _ (by show 1 ≤ 46 + 324 * q0; omega), helper_eval]

/-- Matching labels transport the helper comparison to the buyer comparison. -/
theorem pay {q0 : ℕ} (hit : labelMatch q0 = true ∨ labelMatchRev q0 = true) (r : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (paid : ThreeLowPairRank.Q P (46 + 324 * (q0 + 32768 * r))) :
    ThreeLowPairRank.Q P (82 + 576 * (q0 + 32768 * r)) := by
  unfold ThreeLowPairRank.Q at paid ⊢
  have link : ∀ {f g : Aff} {m n : ℕ}, evenFuel m f = true → evenFuel n g = true →
      norm m f = norm n g → (P (f.eval r) ↔ P (g.eval r)) := by
    intro f g m n hf hg e
    rw [invariant_iterate inv m (f.eval r), invariant_iterate inv n (g.eval r),
      iterate_norm m f hf r, iterate_norm n g hg r, e]
  rw [← buyer_nine, ← buyer_eval]
  rw [← helper_nine, ← helper_eval] at paid
  rcases hit with h | h
  · simp only [labelMatch, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨b, c⟩, b9⟩, c9⟩, lo⟩, hi⟩ := h
    exact (link b c lo).trans (paid.trans (link b9 c9 hi).symm)
  · simp only [labelMatchRev, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨b, c⟩, b9⟩, c9⟩, lo⟩, hi⟩ := h
    exact (link b c9 lo).trans (paid.symm.trans (link b9 c hi).symm)

/-- Conditional payment on a matched prefix, for any weight: the price hypothesis is explicit. -/
theorem supports (W : ℕ → ℕ) {q0 : ℕ} (hit : labelMatch q0 = true ∨ labelMatchRev q0 = true)
    (r : ℕ)
    (price : W (46 + 324 * (q0 + 32768 * r)) < W (82 + 576 * (q0 + 32768 * r))) :
    Supports W (82 + 576 * (q0 + 32768 * r)) (W (82 + 576 * (q0 + 32768 * r))) := by
  intro P inv below
  exact pay hit r inv (below _ (by omega) (by omega) price)

/-- The same at the old rank `Row314PrepaidFrontier.old`. -/
theorem supports_old {q0 : ℕ} (hit : labelMatch q0 = true ∨ labelMatchRev q0 = true) (r : ℕ)
    (price : Row314PrepaidFrontier.old (46 + 324 * (q0 + 32768 * r)) <
      Row314PrepaidFrontier.old (82 + 576 * (q0 + 32768 * r))) :
    Supports Row314PrepaidFrontier.old (82 + 576 * (q0 + 32768 * r))
      (Row314PrepaidFrontier.old (82 + 576 * (q0 + 32768 * r))) :=
  supports _ hit r price

/-- The smallest matched prefix, checked directly. -/
theorem match_5 : labelMatch 5 = true := rfl

set_option maxHeartbeats 0 in
/-- Census over all depth-15 prefixes: 3590 direct matches and 21 crossed ones. -/
theorem census :
    ((List.range 32768).filter labelMatch).length = 3590 ∧
    ((List.range 32768).filter labelMatchRev).length = 21 := by
  constructor <;> decide +kernel

#print axioms census
#print axioms supports
#print axioms supports_old

end CollatzConjecture.Helper46LabelMatch
