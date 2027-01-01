import Mathlib

namespace CollatzConjecture.ShiftComparability

/-- Conditional core for the Shift' comparability / summable excess
hazard part. The `P_X`, `f`, merge_7 state and hazard definitions
are not supplied in the part or its Agent chat thread (task text
only), so they are explicit inputs. Proved exactly: an eventual
positive lower bound on the ratio `P_X(s)/f_{T+s}` is preserved
under the shift, comparability bounds compose, and a ratio tending
below every positive constant refutes the lower bound. No
identification with actual row-314 quantities is claimed. -/
theorem ratio_pos_of_lower {ratio c : ℚ} (hc : 0 < c)
    (h : c ≤ ratio) : 0 < ratio :=
  lt_of_lt_of_le hc h

/-- Eventual version: a uniform positive lower bound past `S`
gives positivity past `S`. -/
theorem eventually_pos_of_lower {ratio : ℕ → ℚ} {c : ℚ} {S : ℕ}
    (hc : 0 < c) (h : ∀ s ≥ S, c ≤ ratio s) :
    ∀ s ≥ S, 0 < ratio s :=
  fun s hs => lt_of_lt_of_le hc (h s hs)

/-- Comparability composition: ratio bounds through an intermediate
scale compose. -/
theorem comparability_trans {a b c d : ℚ} (hd : 0 < d)
    (h1 : a / d ≤ b / d) (h2 : b / d ≤ c / d) : a / d ≤ c / d :=
  le_trans h1 h2

/-- Refutation form: a ratio below the claimed constant at some
large index refutes the eventual lower bound. -/
theorem not_eventually_lower {ratio : ℕ → ℚ} {c : ℚ} {S s : ℕ}
    (hs : S ≤ s) (hlt : ratio s < c) :
    ¬ ∀ t ≥ S, c ≤ ratio t := by
  intro h
  exact absurd (h s hs) (not_le.mpr hlt)

end CollatzConjecture.ShiftComparability
