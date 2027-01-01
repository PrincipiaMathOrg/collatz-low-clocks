import Collatz.Community.Ledger.UnequalClockClassCore

/- Unequal-clock grid exclusion, ninth
   slice (lean-aca38d59d447):
   classification extremes. With
   `x + 1 = 2^a * 3^b * w`, `w` odd,
   `3` not dividing `w`, and
   `a + b` in `{E - 1, E}`: an extreme
   exponent forces the other to vanish
   in the top case; odd and not divisible
   by 3 forces `a = b = 0`, `x + 1 = w`,
   and `E <= 1`; and `2^a * 3^b <= x + 1`
   when `w >= 1`. NOT proved: upper-arm
   vertex list, derivation of the
   classification, grid instantiation;
   explicit remaining inputs. -/

namespace UnequalClockExtremeCore

/-- Top-case extremes. -/
theorem top_extremes {a b E : Nat}
    (h : a + b = E) :
    (a = E → b = 0) ∧ (b = E → a = 0) ∧
      (a = 0 → b = E) ∧ (b = 0 → a = E) := by
  refine ⟨fun ha => ?_, fun hb => ?_,
    fun ha => ?_, fun hb => ?_⟩ <;> omega

/-- Lower case: both exponents are
    strictly below `E` when `E >= 1`
    unless the other vanishes... in fact
    each is at most `E - 1`. -/
theorem lower_bounds {a b E : Nat}
    (h : a + b = E - 1) :
    a ≤ E - 1 ∧ b ≤ E - 1 := by
  constructor <;> omega

/-- Odd and not divisible by 3 forces
    trivial exponents. -/
theorem trivial_of_odd_not_three
    {x a b w E : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hw : Odd w) (hw3 : ¬ 3 ∣ w)
    (hsum : a + b = E - 1 ∨ a + b = E)
    (hodd : ¬ Even (x + 1))
    (h3 : ¬ 3 ∣ x + 1) :
    a = 0 ∧ b = 0 ∧ x + 1 = w ∧ E ≤ 1 := by
  have ha : ¬ 1 ≤ a := by
    intro ha
    exact hodd
      ((UnequalClockClassCore.even_iff hx hw).mpr ha)
  have hb : ¬ 1 ≤ b := by
    intro hb
    exact h3
      ((UnequalClockClassCore.three_dvd_iff hx hw3).mpr hb)
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  refine ⟨ha0, hb0, ?_, ?_⟩
  · rw [ha0, hb0] at hx
    simpa using hx
  · rcases hsum with h | h <;> omega

/-- The exponential factor is bounded by
    `x + 1` when `w >= 1`. -/
theorem factor_le {x a b w : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hw : 1 ≤ w) :
    2 ^ a * 3 ^ b ≤ x + 1 := by
  rw [hx]
  exact Nat.le_mul_of_pos_right _ hw

/-- Package with upper-arm/classification
    derivation explicit. -/
theorem package {x a b w E : Nat}
    (hx : x + 1 = 2 ^ a * 3 ^ b * w)
    (hsum : a + b = E - 1 ∨ a + b = E)
    (hw : 1 ≤ w)
    (upperArm derivation : Prop)
    (hu : upperArm) (hd : derivation) :
    upperArm ∧ derivation ∧
      2 ^ a * 3 ^ b ≤ x + 1 ∧
      a ≤ E ∧ b ≤ E :=
  ⟨hu, hd, factor_le hx hw,
    (UnequalClockClassCore.exponent_bounds hsum).1,
    (UnequalClockClassCore.exponent_bounds hsum).2⟩

end UnequalClockExtremeCore
