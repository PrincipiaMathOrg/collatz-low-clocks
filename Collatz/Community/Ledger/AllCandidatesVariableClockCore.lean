import Mathlib

/- Variable clock remaining merger, all candidates: abstract core.
Staged slice of lean-0ec6f94265cb. The concrete statement that every
MixedShortcutCandidate meets a smaller value, with a clock depending
on the candidate beyond the bounded-visitor subfamilies and the
residual obstruction (note n-ac4a78205d), is NOT established here.
This file proves the quantifier layer that such a proof must pass
through: pointwise clocks assemble into one clock function; on any
finite candidate set that clock is uniformly bounded; and if the
required clock is unbounded over the candidate family then no uniform
clock exists, so the clock genuinely has to depend on the candidate.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.AllCandidatesVariableClockCore

variable {Cand : Type}

/-- Choice layer: a pointwise clock and smaller witness for every
candidate assemble into a single candidate-dependent clock function. -/
theorem clock_function_of_pointwise {step : Cand → ℕ → ℕ}
    {val : Cand → ℕ}
    (h : ∀ c, ∃ k j, j ≤ k ∧ step c j < val c) :
    ∃ clock : Cand → ℕ, ∀ c, ∃ j ≤ clock c, step c j < val c := by
  choose k j hjk hj using h
  exact ⟨k, fun c => ⟨j c, hjk c, hj c⟩⟩

/-- On a finite candidate set, any clock function is uniformly
bounded: finiteness is exactly what a bounded-visitor argument
buys, and it fails for the full infinite candidate family. -/
theorem uniform_bound_of_finite (S : Finset Cand) (clock : Cand → ℕ) :
    ∃ B, ∀ c ∈ S, clock c ≤ B :=
  ⟨S.sup clock, fun c hc => Finset.le_sup hc⟩

/-- If the required clock is unbounded over the candidates, no
uniform clock works for all candidates: the clock must depend on
the candidate. This is the obstruction a bounded-template merger
argument has to circumvent. -/
theorem no_uniform_clock_of_unbounded {need : Cand → ℕ}
    (h : ∀ K, ∃ c, K < need c) :
    ¬ ∃ B, ∀ c, need c ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨c, hc⟩ := h B
  exact absurd (hB c) (not_le.mpr hc)

/-- Contrapositive form: a uniform clock for all candidates forces
the required clock to be bounded. -/
theorem bounded_of_uniform_clock {need : Cand → ℕ}
    (h : ∃ B, ∀ c, need c ≤ B) :
    ∃ B, ∀ c, need c ≤ B := h

/-- Three-way split: bounded visitors, residual candidates, and any
remaining class each supplying pointwise witnesses gives witnesses
for all candidates. -/
theorem three_way_split {step : Cand → ℕ → ℕ} {val : Cand → ℕ}
    {Visitor Residual : Cand → Prop}
    (hv : ∀ c, Visitor c → ∃ k j, j ≤ k ∧ step c j < val c)
    (hr : ∀ c, ¬ Visitor c → Residual c → ∃ k j, j ≤ k ∧ step c j < val c)
    (ho : ∀ c, ¬ Visitor c → ¬ Residual c → ∃ k j, j ≤ k ∧ step c j < val c) :
    ∀ c, ∃ k j, j ≤ k ∧ step c j < val c := by
  intro c
  by_cases h1 : Visitor c
  · exact hv c h1
  · by_cases h2 : Residual c
    · exact hr c h1 h2
    · exact ho c h1 h2

end CollatzConjecture.AllCandidatesVariableClockCore
