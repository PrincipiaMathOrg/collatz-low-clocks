import Mathlib
/- Variable clock: least-window slice. Concrete candidate/clock
discharge NOT established. Abstract least-clock accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.VariableClockLeastWindowCore
theorem exists_least_clock {Cand : Type*} {s : Finset Cand}
    (hs : s.Nonempty) (clock : Cand → ℕ) :
    ∃ c ∈ s, ∀ d ∈ s, clock c ≤ clock d := by
  obtain ⟨c, hc, hmin⟩ := s.exists_min_image clock hs
  exact ⟨c, hc, fun d hd => hmin d hd⟩
theorem least_le_bound {Cand : Type*} {s : Finset Cand} {clock : Cand → ℕ}
    {c d : Cand} (hc : c ∈ s) (hd : d ∈ s)
    (hmin : ∀ x ∈ s, clock c ≤ clock x) : clock c ≤ clock d := hmin d hd
theorem common_bound_pair {a b : ℕ} : a ≤ max a b ∧ b ≤ max a b :=
  ⟨le_max_left a b, le_max_right a b⟩
theorem hit_before_bound {hit j B : ℕ} (h : hit ≤ j) (hj : j ≤ B) : hit ≤ B :=
  le_trans h hj
theorem window_sum_le {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) : a + b ≤ 2 * B := by omega
end CollatzConjecture.VariableClockLeastWindowCore
