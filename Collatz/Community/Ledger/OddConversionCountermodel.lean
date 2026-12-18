import Mathlib

namespace CollatzConjecture.OddConversionCountermodel

/-- The evens below `2 * N` number exactly `N`: density `1 / 2`
among all integers in the window. -/
theorem card_evens_range_two_mul (N : ℕ) :
    ((Finset.range (2 * N)).filter Even).card = N := by
  have h : (Finset.range (2 * N)).filter Even
      = (Finset.range N).image (fun y => 2 * y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, by omega, by ring⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by omega, ⟨y, by ring⟩⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by omega),
    Finset.card_range]

/-- None of those evens is an odd start. -/
theorem card_odd_evens (N : ℕ) :
    (((Finset.range (2 * N)).filter Even).filter Odd).card = 0 := by
  have hempty : ((Finset.range (2 * N)).filter Even).filter Odd = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
      iff_false]
    rintro ⟨⟨_, y, rfl⟩, t, ht⟩
    omega
  rw [hempty]
  simp

/-- Countermodel schema: positive all-integer density (`N` of `2N`,
i.e. one half) does not imply any odd-start count. A bridge needs
extra parity/odd-start input beyond all-integer density. -/
theorem density_not_imply_odd_count {N : ℕ} (hN : 0 < N) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (2 * N) ∧ S.card = N ∧
      (S.filter Odd).card = 0 := by
  exact ⟨(Finset.range (2 * N)).filter Even, Finset.filter_subset _ _,
    card_evens_range_two_mul N, card_odd_evens N⟩

end CollatzConjecture.OddConversionCountermodel
