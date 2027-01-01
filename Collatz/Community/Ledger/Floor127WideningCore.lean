/- Floor127 chart widening512: coverage arithmetic core.
   Part lean-bd9b9179a40a.  The five lines, hub classes and Kept
   identification are explicit hypotheses; this file proves the
   stated count arithmetic: widening adds 46 residues, from 729 to
   775 out of 3^26, with the corresponding density comparison. -/

namespace Floor127WideningCore

theorem add46 : 729 + 46 = 775 := by decide

theorem gain_pos : 729 < 775 := by decide

/-- Density comparison cleared of denominators: 775/3^26 > 729/3^26
    iff 775 * 3^26 > 729 * 3^26. -/
theorem density_gain : 729 * 3 ^ 26 < 775 * 3 ^ 26 := by
  have h : 0 < 3 ^ 26 := Nat.pow_pos (by decide)
  obtain ⟨d, hd⟩ : ∃ d, 775 = 729 + (d + 1) := ⟨45, by decide⟩
  rw [hd, Nat.add_mul]
  have hpos : 0 < (d + 1) * 3 ^ 26 := Nat.mul_pos (by omega) h
  omega

/-- Hub classes modulo 512: widening by 512 preserves residues. -/
theorem hub_residue (z : Nat) : (z + 512) % 512 = z % 512 := by
  omega

/-- Assembly with line/hub/Kept identification explicit. -/
theorem package
    (line hub kept : Nat → Prop)
    (hfive : ∀ i, i < 5 → line i)
    (hhub : ∀ z, hub (z % 512))
    (hkept : ∀ n, kept n → 729 + 46 = 775)
    (z n : Nat) (hn : kept n) :
    (∀ i, i < 5 → line i) ∧ hub (z % 512) ∧ 729 + 46 = 775 ∧
    729 * 3 ^ 26 < 775 * 3 ^ 26 := by
  exact ⟨hfive, hhub z, hkept n hn, density_gain⟩

end Floor127WideningCore
