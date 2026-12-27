import Mathlib

/- Remaining mergers variable clock: chain slice.
Fifth staged slice of lean-47b2d242d82f, deepening
RemainingMergerCore, MergerClockSumCore, MergerUniformCore and
MergerLeastCore. Concrete MixedShortcutCandidate merger beyond the
bounded visitor and remaining_mergers discharge are NOT established
here. This file proves: chained drops of length five; a witness
within a clock also lies within any larger clock; the least witness
of a candidate with a witness at time zero is zero; family clock sum
over the empty family is zero; inserting a candidate with clock zero
does not change the family clock sum. Collatz is not proved; neither
open step (noDivergentOrbit, noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.MergerChainCore

variable {Cand : Type} [DecidableEq Cand]

/-- Chained drops of length five. -/
theorem chain_drop_five {a b c d e f : ℕ}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) (h5 : e < f) :
    a + 5 ≤ f ∧ a ≠ f := by omega

/-- A witness within a clock lies within any larger clock. -/
theorem witness_mono_clock {step : Cand → ℕ → ℕ} {val : Cand → ℕ}
    {c : Cand} {B B' : ℕ} (hBB : B ≤ B')
    (h : ∃ j ≤ B, step c j < val c) :
    ∃ j ≤ B', step c j < val c := by
  obtain ⟨j, hj, hlt⟩ := h
  exact ⟨j, hj.trans hBB, hlt⟩

/-- Witness at time zero: least witness is zero. -/
theorem least_eq_zero_of_witness_zero {step : Cand → ℕ → ℕ}
    {val : Cand → ℕ} {c : Cand} (h : step c 0 < val c) :
    Nat.find (⟨0, h⟩ : ∃ k, step c k < val c) = 0 :=
  Nat.le_zero.mp (Nat.find_min' _ h)

/-- Family clock sum over the empty family is zero. -/
theorem clock_sum_empty {clock : Cand → ℕ} :
    ∑ i ∈ (∅ : Finset Cand), clock i = 0 := by simp

/-- Inserting a zero-clock candidate does not change the sum. -/
theorem clock_sum_insert_zero {clock : Cand → ℕ} {cands : Finset Cand}
    {c : Cand} (hc : c ∉ cands) (h0 : clock c = 0) :
    ∑ i ∈ insert c cands, clock i = ∑ i ∈ cands, clock i := by
  rw [Finset.sum_insert hc, h0, zero_add]

/-- Every candidate clock is at most the family sum plus its own
clock (trivial bound form for checker accounting). -/
theorem clock_le_sum_add_self {clock : Cand → ℕ} {cands : Finset Cand}
    (c : Cand) :
    clock c ≤ (∑ i ∈ cands, clock i) + clock c := by omega

end CollatzConjecture.MergerChainCore
