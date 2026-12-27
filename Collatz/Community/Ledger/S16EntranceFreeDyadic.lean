import Mathlib

namespace S16EntranceFreeDyadic

/-- The seven entrance exponents from the beta histogram. -/
def betas : List ℕ := [28, 28, 29, 29, 30, 30, 32]

/-- Total dyadic fraction inside a ball of radius `2^(-17)`:
    `∑ 2^(17 - beta) = 57 / 32768 ≈ 0.00174 < 1`. -/
theorem total_fraction :
    (betas.map fun b => (1 : ℚ) / 2 ^ (b - 17)).sum = 57 / 32768 := by
  norm_num [betas]

theorem total_fraction_lt_one :
    (betas.map fun b => (1 : ℚ) / 2 ^ (b - 17)).sum < 1 := by
  rw [total_fraction]; norm_num

/-- Abstract counting core: seven entrance progressions, each contained in a
    single one of the `2048 = 2^11` subclasses modulo `2^28` inside the
    `2^(-17)` ball (since every `beta ≥ 28`), meet at most seven subclasses.
    Hence some subclass is entrance-free. The containment of each progression
    in one subclass is the explicit hypothesis `met`. -/
theorem exists_entrance_free_subclass
    (met : Fin 7 → Fin 2048) :
    ∃ c : Fin 2048, ∀ i : Fin 7, met i ≠ c := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective met := fun c =>
    let ⟨i, hi⟩ := h c; ⟨i, hi⟩
  have hcard := Fintype.card_le_of_surjective met hsurj
  simp at hcard

/-- At most seven of the 2048 subclasses are met. -/
theorem met_card_le (met : Fin 7 → Fin 2048) :
    (Finset.univ.image met).card ≤ 7 := by
  calc (Finset.univ.image met).card ≤ Finset.univ.card := Finset.card_image_le
    _ = 7 := by simp

theorem betas_ge_28 : ∀ b ∈ betas, 28 ≤ b := by
  decide

end S16EntranceFreeDyadic
