import Mathlib.Tactic

namespace CollatzConjecture.Row314RigidLastOddMod9

/-- The rigid last-odd support hypothesis at depth `d ≥ 2`, in the exact
form stated by the part: `cW mod 9` lies in `2^iLast * {4, 7}` modulo 9.
The definition of `cW` itself lives in the requesting part; this file
certifies the complete mod-9 consequence, which is what the EQ count uses. -/
def RigidSupport (cW iLast : ℕ) : Prop :=
  cW % 9 = (2 ^ iLast * 4) % 9 ∨ cW % 9 = (2 ^ iLast * 7) % 9

theorem pow_two_mod9_period (i : ℕ) : 2 ^ (i + 6) % 9 = 2 ^ i % 9 := by
  have h64 : (2 : ℕ) ^ 6 ≡ 1 [MOD 9] := by decide
  rw [pow_add]
  have := h64.mul_left (2 ^ i)
  simpa [Nat.ModEq] using this

/-- Explicit pair of residues for each `iLast mod 6`. -/
theorem support_table (cW iLast : ℕ) (h : RigidSupport cW iLast) :
    (iLast % 6 = 0 ∧ (cW % 9 = 4 ∨ cW % 9 = 7)) ∨
    (iLast % 6 = 1 ∧ (cW % 9 = 5 ∨ cW % 9 = 8)) ∨
    (iLast % 6 = 2 ∧ (cW % 9 = 1 ∨ cW % 9 = 7)) ∨
    (iLast % 6 = 3 ∧ (cW % 9 = 2 ∨ cW % 9 = 5)) ∨
    (iLast % 6 = 4 ∧ (cW % 9 = 1 ∨ cW % 9 = 4)) ∨
    (iLast % 6 = 5 ∧ (cW % 9 = 2 ∨ cW % 9 = 8)) := by
  have hper : ∀ a : ℕ, (2 ^ iLast * a) % 9 = (2 ^ (iLast % 6) * a) % 9 := by
    intro a
    have hbase : 2 ^ iLast ≡ 2 ^ (iLast % 6) [MOD 9] := by
      conv_lhs => rw [← Nat.div_add_mod iLast 6]
      rw [pow_add, pow_mul]
      have h64 : (2 : ℕ) ^ 6 ≡ 1 [MOD 9] := by decide
      have := (h64.pow (iLast / 6)).mul_right (2 ^ (iLast % 6))
      simpa using this
    exact hbase.mul_right a
  have hr : iLast % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hcase : iLast % 6 <;>
    simp [RigidSupport, hper, hcase] at h ⊢ <;> tauto

/-- For fixed `iLast mod 6`, exactly two of the six unit classes mod 9 occur. -/
theorem support_card_two (iLast : ℕ) :
    ({(2 ^ iLast * 4) % 9, (2 ^ iLast * 7) % 9} : Finset ℕ).card = 2 := by
  have hr : iLast % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hper : ∀ a : ℕ, (2 ^ iLast * a) % 9 = (2 ^ (iLast % 6) * a) % 9 := by
    intro a
    have hbase : 2 ^ iLast ≡ 2 ^ (iLast % 6) [MOD 9] := by
      conv_lhs => rw [← Nat.div_add_mod iLast 6]
      rw [pow_add, pow_mul]
      have h64 : (2 : ℕ) ^ 6 ≡ 1 [MOD 9] := by decide
      have := (h64.pow (iLast / 6)).mul_right (2 ^ (iLast % 6))
      simpa using this
    exact hbase.mul_right a
  rw [hper 4, hper 7]
  interval_cases hcase : iLast % 6 <;> decide

/-- EQ count is zero on every target outside the rigid pair: no word with
this `iLast` can have `cW % 9 = target`. -/
theorem eq_count_zero_off_support (cW iLast target : ℕ)
    (h : RigidSupport cW iLast)
    (ht : target ≠ (2 ^ iLast * 4) % 9 ∧ target ≠ (2 ^ iLast * 7) % 9) :
    cW % 9 ≠ target := by
  rcases h with h | h
  · rw [h]; exact fun he => ht.1 he.symm
  · rw [h]; exact fun he => ht.2 he.symm

/-- The support residues are always units mod 9. -/
theorem support_unit (cW iLast : ℕ) (h : RigidSupport cW iLast) :
    cW % 9 ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by
  rcases support_table cW iLast h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    rcases h with h | h <;> simp [h]

#print axioms support_table
#print axioms support_card_two
#print axioms eq_count_zero_off_support

end CollatzConjecture.Row314RigidLastOddMod9
