import Mathlib

/-!
# Row (3;1,3): residue identities for the refused gate helpers

Bookkeeping for the open callback row (3;1,3) of
`TriplingClockThreeDepthSixReduction.Remaining` (Halfwit's analysis n-f14aedeb68, section 2).
With `u = 59 + 144*k`, the G helpers `(4u+1)/3 = 79 + 192k` and `(16u+1)/9 = 105 + 256k`
fall in the DepthSix banned classes 55 mod 72 (when `k % 3 = 1`) and 1 mod 4, and the
forward orbit `T u = 89 + 216k`, `T^2 u = 134 + 324k`, `T^3 u = 67 + 162k` (shortcut map)
has the stated residues mod 9 and mod 81.

These are residue facts only; they close no link of the chain to Collatz.
-/

namespace TriplingRowThreeOneThreeHelperResidues

/-- (1) The helper `(4u+1)/3` for `u = 59 + 144k`. -/
theorem helper_four (k : ℕ) :
    4 * (59 + 144 * k) + 1 = 3 * (79 + 192 * k) ∧
    (79 + 192 * k) % 8 = 7 ∧
    ((79 + 192 * k) % 9 = 1 ↔ k % 3 = 1) := by
  refine ⟨by omega, by omega, by omega⟩

/-- (1, consequence) If `k % 3 = 1` the helper `(4u+1)/3` lies in 55 mod 72. -/
theorem helper_four_mod72 (k : ℕ) (hk : k % 3 = 1) : (79 + 192 * k) % 72 = 55 := by
  omega

/-- (2) The helper `(16u+1)/9` for `u = 59 + 144k`. -/
theorem helper_sixteen (k : ℕ) :
    16 * (59 + 144 * k) + 1 = 9 * (105 + 256 * k) ∧
    (105 + 256 * k) % 4 = 1 := by
  refine ⟨by omega, by omega⟩

/-- (3) Residues mod 9 of `u, T u, T^2 u, T^3 u`. -/
theorem orbit_mod9 (k : ℕ) :
    (59 + 144 * k) % 9 = 5 ∧
    (89 + 216 * k) % 9 = 8 ∧
    (134 + 324 * k) % 9 = 8 ∧
    (67 + 162 * k) % 9 = 4 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- (3) Residues mod 81 of `u, T u, T^2 u, T^3 u`. -/
theorem orbit_mod81 (k : ℕ) :
    ((89 + 216 * k) % 81 = 8 ↔ k % 3 = 0) ∧
    (134 + 324 * k) % 81 = 53 ∧
    (67 + 162 * k) % 81 = 67 ∧
    (59 + 144 * k) % 81 ≠ 8 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- All of the above in one statement. -/
theorem helper_residues (k : ℕ) :
    (4 * (59 + 144 * k) + 1 = 3 * (79 + 192 * k) ∧
      (79 + 192 * k) % 8 = 7 ∧
      ((79 + 192 * k) % 9 = 1 ↔ k % 3 = 1) ∧
      (k % 3 = 1 → (79 + 192 * k) % 72 = 55)) ∧
    (16 * (59 + 144 * k) + 1 = 9 * (105 + 256 * k) ∧ (105 + 256 * k) % 4 = 1) ∧
    ((59 + 144 * k) % 9 = 5 ∧ (89 + 216 * k) % 9 = 8 ∧ (134 + 324 * k) % 9 = 8 ∧
      (67 + 162 * k) % 9 = 4 ∧
      ((89 + 216 * k) % 81 = 8 ↔ k % 3 = 0) ∧ (134 + 324 * k) % 81 = 53 ∧
      (67 + 162 * k) % 81 = 67 ∧ (59 + 144 * k) % 81 ≠ 8) := by
  obtain ⟨a1, a2, a3⟩ := helper_four k
  obtain ⟨b1, b2⟩ := helper_sixteen k
  obtain ⟨c1, c2, c3, c4⟩ := orbit_mod9 k
  obtain ⟨d1, d2, d3, d4⟩ := orbit_mod81 k
  exact ⟨⟨a1, a2, a3, helper_four_mod72 k⟩, ⟨b1, b2⟩, ⟨c1, c2, c3, c4, d1, d2, d3, d4⟩⟩

end TriplingRowThreeOneThreeHelperResidues
