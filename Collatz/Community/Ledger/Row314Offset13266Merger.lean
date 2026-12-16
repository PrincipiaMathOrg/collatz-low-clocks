import Collatz.Community.Ledger.Thin43Transport
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.OriginalPaidRayResidual
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314Offset13266Merger

open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CommonRank (parent Paid)

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- The chart of the offset-13266 part: `B = 3182690386 + 5159780352*u` and
`A = K * 2^30 * B` with `K = Row314CostedPointed.K`. -/
abbrev chartB (u : ℕ) : ℕ := 3182690386 + 5159780352 * u
abbrev chartA (u : ℕ) : ℕ := Row314CostedPointed.K * 2^30 * chartB u

/-- The unique compatible caller form at the rebased chart parameter. -/
abbrev callerForm : Form := ⟨59698, 9 * 2^30⟩

/-- `A` is divisible by `2^31` because the chart value `B u` is even. -/
theorem chartA_dvd (u : ℕ) : 2^31 ∣ chartA u :=
  ⟨Row314CostedPointed.K * (1591345193 + 2579890176 * u), by
    unfold chartA chartB; ring⟩

/-- Caller/terminal compatibility at the rebased parameter:
`2 * C = 9 * c + 2` for `C = 59698 + 9 * 2^30 * w`, `c = 13266 + 2^31 * w`. -/
theorem caller_compat (w : ℕ) :
    2 * (59698 + 9 * 2^30 * w) = 9 * (13266 + 2^31 * w) + 2 := by ring

theorem lower29 (w : ℕ) :
    shortcutStep^[29] (59698 + 9 * 2^30 * w) = 533 + 86093442 * w := by
  have h := endpoint_value callerForm 29 w ⟨18, by ring⟩
  rw [show endpoint callerForm 29 = ⟨533, 86093442⟩ by decide +kernel] at h
  exact h

theorem upper29 (w : ℕ) :
    shortcutStep^[29] (9 * (59698 + 9 * 2^30 * w) - 1) = 533 + 86093442 * w := by
  have h := endpoint_value (upper callerForm) 29 w ⟨162, by decide⟩
  rw [show endpoint (upper callerForm) 29 = ⟨533, 86093442⟩ by decide +kernel,
    upper_value callerForm w (by decide)] at h
  exact h

/-- Both ordinary arms of the caller `59698 + 9 * 2^30 * w` merge at clock 29. -/
theorem merged_caller (w : ℕ) :
    OriginalPaidRayResidual.Merged (59698 + 9 * 2^30 * w) :=
  ⟨29, (lower29 w).trans (upper29 w).symm⟩

/-- The caller is `parent h` at `h = 207 + 33554432 * w`, so this height is
paid at every weight by the merger disjunct of `Row314CommonRank.Paid`. -/
theorem paid_caller (W : ℕ → ℕ) (w : ℕ) : Paid W (207 + 33554432 * w) := by
  have hp : parent (207 + 33554432 * w) = 59698 + 9 * 2^30 * w := by
    unfold parent; ring
  refine Or.inl ?_
  rw [hp]
  exact merged_caller w

/-- Conditional offset-13266 exclusion. The hypothesis `unique` is the
selected-terminal replay uniqueness of note n-16f2d12659 (the only compatible
chosen caller of `A + 13266` has the merged form above); it is not proved
here. Under it, a `Mark` witness would give a residual height `h` with
`¬Paid (oldWeight ...) h`, contradicting `paid_caller`. -/
theorem not_mark_of_unique (u : ℕ)
    (unique : ∀ h, Row314CostedPointed.terminal h (chartA u + 13266) →
      ∃ w, chartA u = 2^31 * w ∧ h = 207 + 33554432 * w) :
    ¬ Thin43Transport.Mark (chartA u + 13266) := by
  intro hit
  obtain ⟨_own, h, _guard, residual, _h8, terminalHit, _bound⟩ := hit
  obtain ⟨w, _hw, rfl⟩ := unique h terminalHit
  exact residual.2.2.2.1 (paid_caller _ w)

#print axioms chartA_dvd
#print axioms caller_compat
#print axioms lower29
#print axioms upper29
#print axioms merged_caller
#print axioms paid_caller
#print axioms not_mark_of_unique

end CollatzConjecture.Row314Offset13266Merger
