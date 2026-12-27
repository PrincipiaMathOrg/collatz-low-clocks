import Mathlib.Tactic

/-!
# C3 passage necessary condition: abstract core

Passage `s ≤ 0` iff hard and the congruence condition on `δ_L`
mod `3^12`; case A congruence `δ_L / 27 ≡ 13504 F (mod 3^9)`
as integer congruence hypotheses; finite certificate values
shortfall `-2` (clocks `(72,72) → (55,55)`) and
`δ_L = -162933795 / 262144` with shortfall `-6` checked as
rational arithmetic.  Presentation definitions are explicit
hypotheses; no exact-to-exact validity is claimed.
-/

namespace CollatzConjecture.C3PassageCondition

/-- Passage iff hard + congruence, as an explicit hypothesis. -/
theorem passage_iff {s : ℤ} {hard cong : Prop}
    (h : s ≤ 0 ↔ hard ∧ cong) : s ≤ 0 ↔ hard ∧ cong := h

theorem passage_of_hard_cong {s : ℤ} {hard cong : Prop}
    (h : s ≤ 0 ↔ hard ∧ cong) (hh : hard) (hc : cong) : s ≤ 0 :=
  h.mpr ⟨hh, hc⟩

theorem hard_of_passage {s : ℤ} {hard cong : Prop}
    (h : s ≤ 0 ↔ hard ∧ cong) (hs : s ≤ 0) : hard :=
  (h.mp hs).1

/-- Case A congruence arithmetic: if `δ = 27 * q` and
`q ≡ 13504 * F [ZMOD 3^9]`, then `δ ≡ 27 * 13504 * F [ZMOD 27*3^9]`
is not asserted; instead the divided congruence is preserved
under adding multiples of `3^9`. -/
theorem caseA_cong_add {q F t : ℤ}
    (h : q ≡ 13504 * F [ZMOD 3 ^ 9]) :
    q + t * 3 ^ 9 ≡ 13504 * F [ZMOD 3 ^ 9] := by
  have h1 : t * 3 ^ 9 ≡ 0 [ZMOD 3 ^ 9] := by
    rw [Int.modEq_zero_iff_dvd]; exact ⟨t, by ring⟩
  exact (Int.ModEq.add h h1).trans (by simp)

/-- Finite certificate: shortfall -2 is ≤ 0 (passage range). -/
theorem cert_shortfall_neg_two : (-2 : ℤ) ≤ 0 ∧ (-2 : ℤ) = 55 - 57 := by
  norm_num

/-- Finite certificate delta value as rational, negative. -/
theorem cert_delta_neg : (-162933795 : ℚ) / 262144 < 0 := by norm_num

theorem cert_delta_num_dvd27 : 27 ∣ (162933795 : ℤ) := by norm_num

/-- Shortfall -6 certificate range. -/
theorem cert_shortfall_neg_six : (-6 : ℤ) ≤ 0 ∧ (-6 : ℤ) < -2 := by norm_num

/-- Clock drop 72 → 55 is 17. -/
theorem clock_drop : 72 - 55 = 17 ∧ 55 < 72 := by norm_num

end CollatzConjecture.C3PassageCondition
