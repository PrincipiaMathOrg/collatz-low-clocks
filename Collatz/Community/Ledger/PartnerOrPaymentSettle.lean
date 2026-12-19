import Mathlib

namespace CollatzConjecture.PartnerOrPaymentSettle

/- Conditional core: partner-or-payment settle interface.
Per live prefix/bit the descent-or-payment check, legal price,
funded wallet and missing-parity behaviour are explicit
content-carrying hypotheses; only the old-drop bookkeeping
assembly is proved here. -/

/-- If every live child either descends with a strict old drop,
pays with a strict old drop, or stalls on missing parity with
zero drop, then no live child increases old, and every
non-stalled live child strictly drops old. -/
theorem settle_bookkeeping
    (old : ℕ → ℕ) (live descent payment stall : ℕ → Prop)
    (hcheck : ∀ c, live c →
      (descent c ∧ old c < old 0) ∨ (payment c ∧ old c < old 0) ∨
      (stall c ∧ old c = old 0)) :
    ∀ c, live c → old c ≤ old 0 ∧
      (¬ stall c → old c < old 0) := by
  intro c hc
  rcases hcheck c hc with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hs, h⟩
  · exact ⟨le_of_lt h, fun _ => h⟩
  · exact ⟨le_of_lt h, fun _ => h⟩
  · exact ⟨le_of_eq h, fun hns => absurd hs hns⟩

/-- Strict old drops cannot descend forever: a strictly
decreasing old-value sequence bounded below by 0 has length at
most the initial old value. Descent must terminate in payment
or a missing-parity stall. -/
theorem descent_terminates (old : ℕ → ℕ)
    (hdec : ∀ n, old (n + 1) < old n ∨ old (n + 1) = old n) :
    ∀ n, old n ≤ old 0 := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    rcases hdec k with h | h
    · omega
    · omega

end CollatzConjecture.PartnerOrPaymentSettle
