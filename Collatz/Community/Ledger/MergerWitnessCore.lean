import Mathlib
/- Remaining mergers variable clock: witness slice. Concrete
MixedShortcutCandidate, MeetsSmaller and remaining_mergers discharge
are NOT established. Abstract finite witness/clock accounting only.
Collatz not proved; neither open step discharged. -/
namespace CollatzConjecture.MergerWitnessCore
theorem exists_clock_le_of_nonempty {Cand : Type*} {s : Finset Cand}
    (hs : s.Nonempty) (clock : Cand → ℕ) :
    ∃ c ∈ s, ∀ d ∈ s, clock c ≤ clock d := by
  obtain ⟨c, hc, hmin⟩ := s.exists_min_image clock hs
  exact ⟨c, hc, fun d hd => hmin d hd⟩
theorem witness_clock_le_bound {Cand : Type*} {s : Finset Cand}
    {clock : Cand → ℕ} {B : ℕ} (hB : ∀ c ∈ s, clock c ≤ B)
    {c : Cand} (hc : c ∈ s) : clock c ≤ B := hB c hc
theorem meets_trans {a b c : ℕ} (h₁ : a < b) (h₂ : b ≤ c) : a < c := by omega
theorem clock_sum_le_card_mul {Cand : Type*} (s : Finset Cand)
    {clock : Cand → ℕ} {B : ℕ} (hB : ∀ c ∈ s, clock c ≤ B) :
    ∑ c ∈ s, clock c ≤ s.card * B := by
  calc ∑ c ∈ s, clock c ≤ ∑ _c ∈ s, B := Finset.sum_le_sum hB
  _ = s.card * B := by simp [Finset.sum_const, nsmul_eq_mul]
theorem no_witness_of_all_gt {Cand : Type*} {s : Finset Cand}
    {clock : Cand → ℕ} {B : ℕ} (h : ∀ c ∈ s, B < clock c) :
    ¬ ∃ c ∈ s, clock c ≤ B := by
  rintro ⟨c, hc, hle⟩; exact absurd hle (not_le.mpr (h c hc))
end CollatzConjecture.MergerWitnessCore
