import Collatz.Community.Ledger.MultiplierObstructionData
import Collatz.Community.Ledger.BinaryAlphabetCycles

namespace CollatzConjecture.MultiplierObstructionWitness

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

/-- A finite certificate for every possible nontrivial rotation, not a search
over multipliers. -/
theorem rotation_zero_iff (i : Fin 253) :
    word.rotate i.val = word ↔ i.val = 0 := by
  have h : ∀ j : Fin 253, word.rotate j.val = word ↔ j.val = 0 := by decide
  exact h i

theorem word_primitive_rotations : BinaryAlphabet.PrimitiveRotations word := by
  unfold BinaryAlphabet.PrimitiveRotations
  intro i j he
  apply Fin.ext
  have hi : i.val < 253 := by simpa only [word_length] using i.isLt
  have hj : j.val < 253 := by simpa only [word_length] using j.isLt
  have hshift := congrArg (fun l : List ℕ => l.rotate (253 - i.val)) he
  simp only [List.rotate_rotate] at hshift
  rw [show i.val + (253 - i.val) = 253 by omega] at hshift
  have hfull : word.rotate 253 = word := by
    simpa only [word_length] using List.rotate_length word
  rw [hfull] at hshift
  have hmod : word.rotate ((j.val + (253 - i.val)) % 253) = word := by
    have hm := List.rotate_mod word (j.val + (253 - i.val))
    have hm' : word.rotate ((j.val + (253 - i.val)) % 253) =
        word.rotate (j.val + (253 - i.val)) := by
      simpa only [word_length] using hm
    exact hm'.trans hshift.symm
  have hz := (rotation_zero_iff
    ⟨(j.val + (253 - i.val)) % 253, Nat.mod_lt _ (by decide)⟩).mp hmod
  change (j.val + (253 - i.val)) % 253 = 0 at hz
  omega

theorem numerator_coprime : Nat.Coprime shapeDenominator (wordNumerator word) := by
  decide

theorem root_denominator : (cycleRoot word).den = shapeDenominator := by
  rw [cycleRoot_den word word_denominator_pos, word_denominator,
    numerator_coprime.gcd_eq_one, Nat.div_one]

theorem root_denominator_gt_one : 1 < (cycleRoot word).den := by
  rw [root_denominator]
  decide

/-- This stronger-than-required integer numerator certificate covers every
phase of the actual word. -/
theorem phase_numerator_gt (i : Fin 253) :
    12827 * shapeDenominator < wordNumerator (word.rotate i.val) := by
  have h : ∀ j : Fin 253,
      12827 * shapeDenominator < wordNumerator (word.rotate j.val) := by decide
  exact h i

theorem phase_root_gt (i : Fin word.length) :
    (12827 : ℚ) < BinaryAlphabet.phaseRoot word i := by
  have hi : i.val < 253 := by simpa only [word_length] using i.isLt
  have hrot : cycleDenominator (word.rotate i.val) = cycleDenominator word := by
    simp only [cycleDenominator, List.sum_rotate, List.length_rotate]
  have hd : 0 < cycleDenominator (word.rotate i.val) := by
    rw [hrot]
    exact word_denominator_pos
  have hn : cycleDenominatorNat (word.rotate i.val) = shapeDenominator := by
    simpa only [cycleDenominatorNat, List.sum_rotate, List.length_rotate] using word_denominator
  have hc : (shapeDenominator : ℤ) = cycleDenominator (word.rotate i.val) := by
    rw [← hn]
    exact cycleDenominatorNat_cast _ hd
  have hpos : 0 < ((cycleDenominator (word.rotate i.val) : ℤ) : ℚ) := by
    exact_mod_cast hd
  change (12827 : ℚ) <
    (wordNumerator (word.rotate i.val) : ℚ) /
      ((cycleDenominator (word.rotate i.val) : ℤ) : ℚ)
  apply (lt_div_iff₀ hpos).2
  rw [← hc, Int.cast_natCast]
  exact_mod_cast phase_numerator_gt (⟨i.val, hi⟩ : Fin 253)

theorem root_is_not_integral : ¬ ∃ z : ℤ, (z : ℚ) = cycleRoot word := by
  rintro ⟨z, hz⟩
  have hden : (cycleRoot word).den = 1 := by rw [← hz]; simp
  have h := root_denominator_gt_one
  omega

theorem packing_shape_screen :
    12826 * (2 : ℕ) ^ (6 * word.sum) <
      (12826 + 2 * word.length) * 3 ^ (6 * word.length) := by
  rw [word_sum, word_length]
  decide

end CollatzConjecture.MultiplierObstructionWitness
