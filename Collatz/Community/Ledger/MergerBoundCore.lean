import Mathlib
/- Remaining mergers: bound slice. Concrete candidate/meeting
discharge NOT established. Abstract bound accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.MergerBoundCore
theorem bound_mono {clock B C : ℕ} (h : clock ≤ B) (hBC : B ≤ C) : clock ≤ C :=
  le_trans h hBC
theorem exists_le_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) :
    ∃ B ∈ s, ∀ c ∈ s, B ≤ c := by
  obtain ⟨B, hB, hmin⟩ := s.exists_min_image id hs
  exact ⟨B, hB, fun c hc => hmin c hc⟩
theorem sum_le_card_mul_bound (s : Finset ℕ) {B : ℕ}
    (h : ∀ c ∈ s, c ≤ B) : ∑ c ∈ s, c ≤ s.card * B := by
  calc ∑ c ∈ s, c ≤ ∑ _c ∈ s, B := Finset.sum_le_sum h
  _ = s.card * B := by simp [Finset.sum_const]
theorem smaller_of_lt {a b : ℕ} (h : a < b) : a + 1 ≤ b := h
theorem no_smaller_zero {a : ℕ} : ¬ a < 0 := Nat.not_lt_zero a
end CollatzConjecture.MergerBoundCore
