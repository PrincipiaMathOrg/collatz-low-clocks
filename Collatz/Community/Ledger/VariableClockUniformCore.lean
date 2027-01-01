import Mathlib

/- All-candidates variable clock: uniform/least slice.
Staged slice of lean-0ec6f94265cb, deepening
VariableClockLeastCore. Concrete candidate instantiation, uniform
clock over all candidates, and callback identification are NOT
established here. This file proves: least hit times are unique; no
hit occurs before the least hit; any clock at which a hit occurs is
at least the least hit; a finite family has a uniform clock given by
the sum of per-candidate clocks; and if least hits are unbounded
then every proposed uniform bound is exceeded by some candidate.
Collatz is not proved; neither open step (noDivergentOrbit,
noNontrivialCycle) is discharged. -/

namespace CollatzConjecture.VariableClockUniformCore

variable {Cand : Type} {step : Cand → ℕ → ℕ} {val : Cand → ℕ}

/-- Least hit times are unique. -/
theorem least_hit_unique {c : Cand} {m₁ m₂ : ℕ}
    (h₁ : ∀ j, step c j < val c → m₁ ≤ j)
    (hit₂ : step c m₂ < val c)
    (h₂ : ∀ j, step c j < val c → m₂ ≤ j)
    (hit₁ : step c m₁ < val c) :
    m₁ = m₂ :=
  le_antisymm (h₁ m₂ hit₂) (h₂ m₁ hit₁)

/-- No hit occurs strictly before the least hit time. -/
theorem no_hit_before_least {c : Cand} {m j : ℕ}
    (hm : ∀ k, step c k < val c → m ≤ k) (hj : j < m) :
    ¬ step c j < val c :=
  fun h => absurd (hm j h) (by omega)

/-- Any clock at which a hit occurs is at least the least hit. -/
theorem least_le_hit_clock {c : Cand} {m j : ℕ}
    (hm : ∀ k, step c k < val c → m ≤ k)
    (hj : step c j < val c) :
    m ≤ j :=
  hm j hj

/-- Finite family uniform clock: the sum of per-candidate clocks
bounds a hit time for every candidate in the family. -/
theorem finite_family_uniform_sum {S : Finset Cand} {clock : Cand → ℕ}
    (h : ∀ c ∈ S, ∃ j ≤ clock c, step c j < val c) :
    ∀ c ∈ S, ∃ j ≤ ∑ i ∈ S, clock i, step c j < val c := by
  intro c hc
  obtain ⟨j, hj, hlt⟩ := h c hc
  have hle : clock c ≤ ∑ i ∈ S, clock i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hc
  exact ⟨j, hj.trans hle, hlt⟩

/-- If least hits are unbounded, every proposed uniform bound fails
for some candidate: that candidate has no hit within the bound. -/
theorem unbounded_least_defeats_bound
    (hub : ∀ K, ∃ c, ∀ j, step c j < val c → K < j) (B : ℕ) :
    ∃ c, ∀ j ≤ B, ¬ step c j < val c := by
  obtain ⟨c, hc⟩ := hub B
  exact ⟨c, fun j hj hlt => absurd (hc j hlt) (by omega)⟩

/-- Hit drop at the least hit is at least one. -/
theorem least_hit_drop {c : Cand} {m : ℕ}
    (hm : step c m < val c) :
    step c m + 1 ≤ val c :=
  hm

end CollatzConjecture.VariableClockUniformCore
