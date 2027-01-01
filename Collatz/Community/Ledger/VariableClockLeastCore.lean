import Mathlib

/- Variable clock remaining merger, all candidates: least-clock slice.
Second staged slice of lean-0ec6f94265cb, deepening
AllCandidatesVariableClockCore. The concrete statement that every
MixedShortcutCandidate meets a smaller value, with a clock depending
on the candidate beyond the bounded-visitor subfamilies and the
residual obstruction (note n-ac4a78205d), is NOT established here.
This file proves the canonical least hitting clock layer: a pointwise
smaller witness has a least hitting time; that least time is below
every working clock; on a finite candidate set least clocks are
uniformly bounded; if least clocks are unbounded then no uniform
clock can work for all candidates; and raising the target value can
only lower (or keep) the least clock. Collatz is not proved; neither
open step is discharged. -/

namespace CollatzConjecture.VariableClockLeastCore

variable {Cand : Type} {step : Cand → ℕ → ℕ} {val : Cand → ℕ}

/-- Least hitting time exists from any pointwise smaller witness. -/
theorem exists_least_hit {c : Cand}
    (h : ∃ j, step c j < val c) :
    ∃ m, step c m < val c ∧ ∀ j, step c j < val c → m ≤ j := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj => Nat.find_min' h hj⟩

/-- The least hitting time is below every working clock bound. -/
theorem least_le_of_clock {c : Cand} {m k : ℕ}
    (hm : ∀ j, step c j < val c → m ≤ j)
    (hk : ∃ j ≤ k, step c j < val c) : m ≤ k := by
  obtain ⟨j, hjk, hj⟩ := hk
  exact le_trans (hm j hj) hjk

/-- Canonical clock: pointwise witnesses give a clock function whose
value at each candidate is a least hitting time. -/
theorem exists_least_clock
    (h : ∀ c, ∃ j, step c j < val c) :
    ∃ clock : Cand → ℕ,
      (∀ c, step c (clock c) < val c) ∧
      (∀ c j, step c j < val c → clock c ≤ j) := by
  classical
  refine ⟨fun c => Nat.find (h c), fun c => Nat.find_spec (h c),
    fun c j hj => Nat.find_min' (h c) hj⟩

/-- On a finite candidate set, least clocks are uniformly bounded. -/
theorem finite_uniform_least_clock (S : Finset Cand)
    (h : ∀ c, ∃ j, step c j < val c) :
    ∃ B, ∀ c ∈ S, ∃ j ≤ B, step c j < val c := by
  obtain ⟨clock, hhit, -⟩ := exists_least_clock h
  exact ⟨S.sup clock, fun c hc =>
    ⟨clock c, Finset.le_sup hc, hhit c⟩⟩

/-- If least clocks are unbounded, no uniform clock works for all
candidates: any working clock would bound every least clock. -/
theorem no_uniform_clock_of_unbounded_least
    (_h : ∀ c, ∃ j, step c j < val c)
    (hub : ∀ K, ∃ c, ∀ j, step c j < val c → K < j) :
    ¬ ∃ B, ∀ c, ∃ j ≤ B, step c j < val c := by
  rintro ⟨B, hB⟩
  obtain ⟨c, hc⟩ := hub B
  obtain ⟨j, hjB, hj⟩ := hB c
  exact absurd hjB (not_le.mpr (hc j hj))

/-- Raising the target value can only lower the least clock: a hit
against the smaller target is a hit against the larger one. -/
theorem least_clock_antitone_val {c : Cand} {m : ℕ} {val' : ℕ}
    (hval : val c ≤ val')
    (hmhit : step c m < val c)
    (_hm : ∀ j, step c j < val c → m ≤ j)
    (hhit : ∃ j, step c j < val' ∧ ∀ i, step c i < val' → j ≤ i) :
    ∃ j, step c j < val' ∧ j ≤ m := by
  obtain ⟨j, hjhit, hjmin⟩ := hhit
  exact ⟨j, hjhit, hjmin m (lt_of_lt_of_le hmhit hval)⟩

/-- No hit strictly before K forces every hitting time to be at
least K: delay lower bounds are exactly clock lower bounds. -/
theorem clock_ge_of_no_early_hit {c : Cand} {K : ℕ}
    (h : ∀ j < K, ¬ step c j < val c)
    {j : ℕ} (hj : step c j < val c) : K ≤ j := by
  by_contra hlt
  exact h j (Nat.lt_of_not_le hlt) hj

end CollatzConjecture.VariableClockLeastCore
