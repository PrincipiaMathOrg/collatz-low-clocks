import Collatz.Community.Ledger.SecondaryDescentCore

/- S46 secondary descent, return-gap tie slice
   (lean-0c2ca209ad4e).  Following Agent chat advice
   (anton): NovgorodtsevReturnGap separation_shortcut
   forces at least 17,087,915 steps between equal
   stripped prices at two even times above 2^40.
   This file proves the window consequence: no tie at
   a least price inside a shorter window, so the least
   price is attained at a unique time there.  The
   separation itself, Row314CriticalTransfer
   instantiation, and Gap A/B remain explicit unproved
   inputs; remainder released. -/

namespace SecondaryDescentTieCore

/-- Separation constant and floor from the chat advice. -/
theorem constants :
    17087915 = 5 * 3417583 ∧ (2 : Nat) ^ 40 = 1099511627776 := by
  norm_num

/-- No tie in a short window: if equal prices at
    `t₁ < t₂` force `t₂ - t₁ ≥ 17087915`, then two
    times in a window of length `< 17087915` cannot
    carry equal prices. -/
theorem no_tie_in_window
    {price : Nat → Nat} {t₁ t₂ : Nat}
    (hsep : price t₁ = price t₂ → t₁ < t₂ →
      17087915 ≤ t₂ - t₁)
    (hlt : t₁ < t₂) (hwin : t₂ - t₁ < 17087915) :
    price t₁ ≠ price t₂ := by
  intro heq
  have := hsep heq hlt
  omega

/-- Uniqueness of the least-price time in a short
    window: two minimizers in the window coincide. -/
theorem least_time_unique
    {price : Nat → Nat} {t₁ t₂ : Nat}
    (hsep : ∀ a b, price a = price b → a < b →
      17087915 ≤ b - a)
    (hmin : price t₁ = price t₂)
    (hwin : t₂ - t₁ < 17087915 ∧ t₁ - t₂ < 17087915) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · have := hsep t₁ t₂ hmin h; omega
  · exact h
  · have := hsep t₂ t₁ hmin.symm h; omega

/-- Even-time form: equal prices at even times
    `2a < 2b` with separation give `b - a ≥ 8543958`
    (since `2 * 8543958 = 17087916 > 17087915`). -/
theorem even_separation {a b : Nat}
    (h : 17087915 ≤ 2 * b - 2 * a) : 8543958 ≤ b - a := by
  omega

/-- Assembly with separation/instantiation explicit. -/
theorem package
    (separation instantiation gapAB : Prop)
    (hs : separation) (hi : instantiation) (hg : gapAB)
    {price : Nat → Nat} {t₁ t₂ : Nat}
    (hsep : ∀ a b, price a = price b → a < b →
      17087915 ≤ b - a)
    (hmin : price t₁ = price t₂)
    (hwin : t₂ - t₁ < 17087915 ∧ t₁ - t₂ < 17087915) :
    separation ∧ instantiation ∧ gapAB ∧ t₁ = t₂ :=
  ⟨hs, hi, hg, least_time_unique hsep hmin hwin⟩

end SecondaryDescentTieCore
