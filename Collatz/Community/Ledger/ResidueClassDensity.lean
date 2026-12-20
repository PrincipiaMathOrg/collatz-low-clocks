import Mathlib

namespace CollatzConjecture.ResidueClassDensity

/-- A fixed residue class modulo `M` contains exactly `K` numbers
below `M * K`: density `1 / M`. For `M = 2 ^ L`, a fixed parity
word of length `L` covers only the density `2 ^ (-L)` class. -/
theorem card_residue_class {M K r : ℕ} (hM : 0 < M) (hr : r < M) :
    ((Finset.range (M * K)).filter (fun x => x % M = r)).card = K := by
  have hset : (Finset.range (M * K)).filter (fun x => x % M = r)
      = (Finset.range K).image (fun y => r + M * y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxr⟩
      refine ⟨x / M, ?_, ?_⟩
      · by_contra hcon
        push_neg at hcon
        have hle : M * K ≤ M * (x / M) := by
          apply Nat.mul_le_mul (le_refl M) hcon
        have hlt : M * (x / M) ≤ x := Nat.mul_div_le x M
        omega
      · have hdm := Nat.div_add_mod x M
        omega
    · rintro ⟨y, hy, rfl⟩
      constructor
      · have h2 : M * (y + 1) ≤ M * K :=
          Nat.mul_le_mul (le_refl M) hy
        have h3 : M * y + M ≤ M * K := by
          have h4 : M * (y + 1) = M * y + M := by ring
          omega
        omega
      · rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hr
  have hinj : Function.Injective (fun y : ℕ => r + M * y) := by
    intro a b hab
    dsimp only at hab
    have hmul : M * a = M * b := by omega
    exact Nat.eq_of_mul_eq_mul_left hM hmul
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Specialization to parity words: exactly `2 ^ k` numbers below
`2 ^ L * 2 ^ k` lie in a fixed class modulo `2 ^ L`. -/
theorem card_parity_word_class {L k r : ℕ} (hr : r < 2 ^ L) :
    ((Finset.range (2 ^ L * 2 ^ k)).filter
      (fun x => x % 2 ^ L = r)).card = 2 ^ k :=
  card_residue_class (pow_pos (by norm_num) L) hr

end CollatzConjecture.ResidueClassDensity
