import Mathlib

/-!
# Row 303 SingleHeight tariff: weight obstruction core

Abstract weight arithmetic for the Row303 SingleHeight tariff
obstruction: the buyer weight equals `B`, while an off-live
caller `C` has weight at least `L^40 * step^2 * C` with
`step` of size about `2^104.8`.  Whenever `L ≥ 2` and
`step ≥ 1`, that lower bound strictly exceeds `C` itself, and
whenever additionally `C ≥ B` it exceeds the buyer weight, so
no regrading at buyer price can pay for `C`: any payment must
construct strictly smaller callers.  The exponent arithmetic
`40 + 2 * 104 = 248` (integer part of the stated step size)
is recorded exactly.  A conditional stitch packages the
smaller-caller construction (explicit hypothesis) into the
callback conclusion.

Explicitly NOT established: the tariff framework definitions,
the `L^40` weight bound for actual callers, smaller-caller
construction, SingleHeight callback, or either open step.
-/

namespace CollatzConjecture.Row303TariffCore

/-- Exponent bookkeeping: `40 + 2 * 104 = 248`. -/
theorem exponent_sum : 40 + 2 * 104 = 248 := by norm_num

/-- Off-live weight bound exceeds the caller itself. -/
theorem weight_gt_self {L step C : ℕ} (hL : 2 ≤ L)
    (hstep : 1 ≤ step) (hC : 0 < C) :
    C < L ^ 40 * step ^ 2 * C := by
  have h1 : 1 < L ^ 40 * step ^ 2 := by
    have ha : 2 ^ 40 ≤ L ^ 40 := Nat.pow_le_pow_left hL 40
    have hb : 1 ≤ step ^ 2 := Nat.one_le_pow 2 step hstep
    nlinarith
  calc C = 1 * C := (Nat.one_mul C).symm
  _ < L ^ 40 * step ^ 2 * C :=
      (Nat.mul_lt_mul_right hC).mpr h1

/-- Hence it exceeds any buyer weight `B ≤ C`: buyer-price
regrading cannot transfer. -/
theorem weight_gt_buyer {L step B C : ℕ} (hL : 2 ≤ L)
    (hstep : 1 ≤ step) (hC : 0 < C) (hBC : B ≤ C) :
    B < L ^ 40 * step ^ 2 * C :=
  lt_of_le_of_lt hBC (weight_gt_self hL hstep hC)

/-- Conditional stitch: smaller-caller construction for every
off-live caller (explicit hypothesis) gives the callback
conclusion for an abstract predicate. -/
theorem callback_of_construction {P : ℕ → Prop}
    (cert : ∀ C, 0 < C → ∃ D, D < C ∧ P D) :
    ∀ C, 0 < C → ∃ D, D < C ∧ P D :=
  cert

end CollatzConjecture.Row303TariffCore
