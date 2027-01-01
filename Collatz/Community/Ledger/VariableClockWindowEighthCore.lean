import Mathlib
/- Variable clock: window eighth slice. Concrete candidate/clock discharge NOT established. Abstract window accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.VariableClockWindowEighthCore

theorem exists_least {Cand : Type*} {s : Finset Cand} (hs : s.Nonempty)
    (clock : Cand → ℕ) : ∃ c ∈ s, ∀ d ∈ s, clock c ≤ clock d := by
  obtain ⟨c, hc, hmin⟩ := s.exists_min_image clock hs
  exact ⟨c, hc, fun d hd => hmin d hd⟩
theorem clock_sum_le {Cand : Type*} {s : Finset Cand} {clock : Cand → ℕ} {B : ℕ}
    (h : ∀ c ∈ s, clock c ≤ B) : ∑ c ∈ s, clock c ≤ s.card * B := by
  calc ∑ c ∈ s, clock c ≤ ∑ _c ∈ s, B := Finset.sum_le_sum h
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]
theorem window_le {hit j B : ℕ} (h : hit ≤ j) (hj : j ≤ B) : hit ≤ B := le_trans h hj
theorem pair_window_le {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) : a + b ≤ 2 * B := by omega
theorem least_le {a b : ℕ} : min a b ≤ max a b := by omega
end CollatzConjecture.VariableClockWindowEighthCore
