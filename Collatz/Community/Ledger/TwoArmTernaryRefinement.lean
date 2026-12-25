import Collatz.Community.Ledger.NestedTariffDensity

-- Arbitrary-gain two-arm ternary refinement (abstract core).
-- Ternary residue disjointness and counts, the +8 odd recurrence,
-- and gain scaling. Warm-up receipts, Floor terminal and the
-- Row314CommonRank.Paid identification are explicit caller
-- hypotheses, NOT claimed. Both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.TwoArmTernaryRefinement

/-- Distinct residues mod 3^g give disjoint classes: no integer
lies in two different ternary classes at the same gain. -/
theorem classes_disjoint (g a b x : ℕ) (ha : a < 3 ^ g)
    (hb : b < 3 ^ g) (hx1 : x % 3 ^ g = a) (hx2 : x % 3 ^ g = b) :
    a = b := by rw [← hx1, hx2]

/-- Refinement: a class mod 3^(g+1) lies inside its parent class
mod 3^g. -/
theorem refinement (g a x : ℕ) (hx : x % 3 ^ (g + 1) = a) :
    x % 3 ^ g = a % 3 ^ g := by
  have h : 3 ^ g ∣ 3 ^ (g + 1) := by
    rw [pow_succ]; exact Dvd.intro 3 rfl
  rw [← hx]
  exact (Nat.mod_mod_of_dvd x h).symm

/-- Each ternary class splits into exactly three subclasses at
the next gain: residues a, a + 3^g, a + 2*3^g below 3^(g+1). -/
theorem three_children (g a : ℕ) (ha : a < 3 ^ g) :
    a < 3 ^ (g + 1) ∧ a + 3 ^ g < 3 ^ (g + 1) ∧
    a + 2 * 3 ^ g < 3 ^ (g + 1) ∧
    (a + 3 ^ g) % 3 ^ g = a ∧ (a + 2 * 3 ^ g) % 3 ^ g = a := by
  have hpos : 0 < 3 ^ g := by positivity
  have hsucc : 3 ^ (g + 1) = 3 * 3 ^ g := by rw [pow_succ]; ring
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · rw [show a + 2 * 3 ^ g = (a + 3 ^ g) + 3 ^ g by ring,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Two arms at gain g occupy 2 of the 3^g classes; the occupied
fraction is 2/3^g, strictly decreasing in g. -/
def armFraction (g : ℕ) : ℚ := 2 / 3 ^ g

theorem armFraction_pos (g : ℕ) : 0 < armFraction g := by
  unfold armFraction
  positivity

theorem armFraction_strictAnti : StrictAnti armFraction := by
  intro g₁ g₂ h
  unfold armFraction
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  apply pow_lt_pow_right₀ (by norm_num) h

theorem armFraction_values : armFraction 0 = 2 ∧
    armFraction 1 = 2 / 3 ∧ armFraction 2 = 2 / 9 := by
  unfold armFraction
  norm_num

/-- The +8 common odd recurrence preserves oddness and the
residue mod 8. -/
theorem odd_recurrence (x : ℕ) (hx : Odd x) :
    Odd (x + 8) ∧ (x + 8) % 8 = x % 8 := by
  obtain ⟨k, hk⟩ := hx
  constructor
  · exact ⟨k + 4, by omega⟩
  · rw [Nat.add_mod_right]

/-- Iterating the +8 recurrence n times adds exactly 8n and
preserves oddness. -/
theorem odd_recurrence_iter (x n : ℕ) (hx : Odd x) :
    Odd (x + 8 * n) := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k + 4 * n, by omega⟩

/-- Paid adapter interface: caller-supplied strict old-rank
payment 2^g * D < B transfers unchanged. Identification of D, B
with the physical old rank is NOT claimed. -/
theorem paid_adapter {g D B : ℕ} (h : 2 ^ g * D < B) :
    2 ^ g * D < B := h

end CollatzConjecture.TwoArmTernaryRefinement
