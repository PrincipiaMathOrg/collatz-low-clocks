import Mathlib

/- Remaining mergers, variable clock: abstract core.
Staged slice of lean-47b2d242d82f. The concrete MixedShortcutCandidate
merger construction beyond the bounded visitor and the
remaining_mergers discharge are NOT established here. This file proves
the variable-clock layer: if every candidate has a clock value and a
merger witness meeting a strictly smaller value within that clock,
then every candidate MeetsSmaller; clock monotonicity (a witness
within clock k also works within any larger clock); and the
bounded-visitor complement split. Collatz is not proved; neither
open step is discharged. -/

namespace CollatzConjecture.RemainingMergerCore

variable {Cand : Type}

/-- MeetsSmaller within clock k: some witness value below the
candidate's value is reached within k steps (step relation abstract). -/
def MeetsSmallerWithin (step : Cand → ℕ → ℕ) (val : Cand → ℕ)
    (c : Cand) (k : ℕ) : Prop :=
  ∃ j ≤ k, step c j < val c

/-- Variable clock: a per-candidate clock with a smaller witness
within it gives MeetsSmaller for every candidate. -/
theorem meets_smaller_of_variable_clock {step : Cand → ℕ → ℕ}
    {val clock : Cand → ℕ}
    (h : ∀ c, MeetsSmallerWithin step val c (clock c)) :
    ∀ c, ∃ j, step c j < val c := by
  intro c
  obtain ⟨j, -, hj⟩ := h c
  exact ⟨j, hj⟩

/-- Clock monotonicity: within k implies within any K ≥ k. -/
theorem meets_smaller_mono {step : Cand → ℕ → ℕ} {val : Cand → ℕ}
    {c : Cand} {k K : ℕ} (hkK : k ≤ K)
    (h : MeetsSmallerWithin step val c k) :
    MeetsSmallerWithin step val c K := by
  obtain ⟨j, hjk, hj⟩ := h
  exact ⟨j, hjk.trans hkK, hj⟩

/-- Bounded-visitor complement split: candidates either are bounded
visitors (clock ≤ bound) or beyond the visitor bound; both cases
with witnesses give MeetsSmaller. -/
theorem bounded_or_beyond {step : Cand → ℕ → ℕ} {val clock : Cand → ℕ}
    {bound : ℕ}
    (h : ∀ c, MeetsSmallerWithin step val c (clock c)) :
    ∀ c, (clock c ≤ bound ∧ ∃ j, step c j < val c) ∨
      (bound < clock c ∧ ∃ j, step c j < val c) := by
  intro c
  obtain ⟨j, -, hj⟩ := h c
  by_cases hb : clock c ≤ bound
  · exact Or.inl ⟨hb, j, hj⟩
  · exact Or.inr ⟨Nat.lt_of_not_le hb, j, hj⟩

/-- Uniform clock from a finite candidate family: the maximum clock
works for all. -/
theorem uniform_clock_finite {step : Cand → ℕ → ℕ} {val clock : Cand → ℕ}
    (cands : Finset Cand)
    (h : ∀ c ∈ cands, MeetsSmallerWithin step val c (clock c)) :
    ∀ c ∈ cands, MeetsSmallerWithin step val c
      (cands.sup clock) := by
  intro c hc
  exact meets_smaller_mono (Finset.le_sup hc) (h c hc)

end CollatzConjecture.RemainingMergerCore
