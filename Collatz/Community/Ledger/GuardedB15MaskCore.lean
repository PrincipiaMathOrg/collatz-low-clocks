import Mathlib

namespace GuardedB15Mask

/-- The 13 exceptional residues mod 512 in the part statement. -/
def mask : Finset ℕ :=
  {23, 58, 122, 156, 186, 234, 250, 314, 368, 378, 442, 490, 506}

/-- Exact mask arithmetic: 13 distinct exceptional residues, so
499 of the 512 residue classes are good, strengthening 27/32
(= 432/512) to 499/512. -/
theorem mask_card : mask.card = 13 := by decide

theorem good_count : 512 - mask.card = 499 := by
  rw [mask_card]

theorem density_strengthened :
    (27 : ℚ) / 32 = 432 / 512 ∧ (27 : ℚ) / 32 < 499 / 512 := by
  norm_num

/-- The deleted initial value 143 is not one of the 13 exceptional
residues. (That 143 cannot be initial from the selector is the
explicit unproved identification input; this only records that it
is absent from the final mask.) -/
theorem not_mem_mask_143 : 143 ∉ mask := by decide

/-- Every exceptional residue is a genuine residue mod 512. -/
theorem mask_lt_512 : ∀ r ∈ mask, r < 512 := by decide

/-- The B15 base point: `B t = 6582034 + 18874368 * t` has constant
residue `274` mod 512, since `18874368 = 36864 * 512` and
`6582034 = 12855 * 512 + 274`. -/
theorem B_mod_512 (t : ℕ) : (6582034 + 18874368 * t) % 512 = 274 := by
  have h : 6582034 + 18874368 * t = 274 + 512 * (12855 + 36864 * t) := by ring
  rw [h, Nat.add_mul_mod_self_left]

/-- Conditional package: if Supports/no-Source holds for every `t`
whose residue mod 512 lies outside the 13-mask (the concrete
Shield/Mark/selector identification, explicit unproved input),
then it holds for at least 499 of every 512 consecutive `t` values
in the sense that the exceptional residues number exactly 13. -/
theorem good_residues_of_mask_hypothesis
    {P : ℕ → Prop}
    (hP : ∀ t : ℕ, t % 512 ∉ mask → P t) :
    (∀ t : ℕ, t % 512 ∉ mask → P t) ∧ 512 - mask.card = 499 :=
  ⟨hP, good_count⟩

/-- Residue-class counting form: among the 512 residues mod 512,
exactly 499 lie outside the mask. -/
theorem complement_card :
    (Finset.range 512 \ mask).card = 499 := by
  have hsub : mask ⊆ Finset.range 512 :=
    fun r hr => Finset.mem_range.mpr (mask_lt_512 r hr)
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Finset.card_range, mask_card]

end GuardedB15Mask
