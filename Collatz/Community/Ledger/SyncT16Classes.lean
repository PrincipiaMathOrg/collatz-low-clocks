import Mathlib.Tactic

namespace CollatzConjecture.SyncT16Classes

theorem class_arith {h : ℕ} (h70 : h % 2048 = 70) :
    ∃ k, h = 70 + 2048 * k ∧ (82 + 288 * h) % 576 = 82 := by
  refine ⟨h / 2048, by omega, by omega⟩

theorem class_arith178 {h : ℕ} (h178 : h % 2048 = 178) :
    ∃ k, h = 178 + 2048 * k ∧ (82 + 288 * h) % 576 = 82 := by
  refine ⟨h / 2048, by omega, by omega⟩

theorem sync_of_itinerary {T : ℕ → ℕ} {B : ℕ}
    (h : T^[16] B = T^[16] (9 * B - 1)) :
    ∃ t ≤ 16, T^[t] B = T^[t] (9 * B - 1) :=
  ⟨16, le_rfl, h⟩

end CollatzConjecture.SyncT16Classes
