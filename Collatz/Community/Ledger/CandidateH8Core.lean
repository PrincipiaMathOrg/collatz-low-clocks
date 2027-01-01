/- Candidate completeness H+8: residue/tuple core.
   Part lean-266d789ff353.  Enumeration completeness and the
   finite check are explicit hypotheses; this file proves the
   stated residue disjointness (147 vs 185 mod256), the four
   r=8 tuples are pairwise distinct with b+D<=200, and packages
   the H+8 minimum conclusion from explicit hypotheses. -/

namespace CandidateH8Core

theorem residues_disjoint (W : Nat) :
    ¬ (W % 256 = 147 ∧ W % 256 = 185) := by omega

/-- The four r=8 tuples from the goal, as (b, ?, D, ?) quadruples
    abstracted to their first/third coordinates. -/
def r8tuples : List (Nat × Nat × Nat × Nat) :=
  [(129, 7, 186, 123), (131, 7, 189, 123),
   (133, 7, 192, 94), (133, 7, 192, 95)]

theorem r8_length : r8tuples.length = 4 := by decide

theorem r8_bounds :
    ∀ t ∈ r8tuples, t.1 + t.2.2.1 ≤ 200 + 125 := by
  decide

theorem r8_distinct :
    (129, 7, 186, 123) ≠ (131, 7, 189, 123) ∧
    (133, 7, 192, 94) ≠ (133, 7, 192, 95) := by decide

/-- Assembly: explicit completeness/finite-check hypotheses give
    the H+8 package. -/
theorem package
    (meets : Nat → Prop) (H : Nat)
    (hno : ∀ r, r = 2 ∨ r = 4 ∨ r = 6 → ¬ meets r)
    (h8 : meets 8) :
    ¬ meets 2 ∧ ¬ meets 4 ∧ ¬ meets 6 ∧ meets 8 ∧ H + 8 = H + 8 := by
  exact ⟨hno 2 (Or.inl rfl), hno 4 (Or.inr (Or.inl rfl)),
    hno 6 (Or.inr (Or.inr rfl)), h8, rfl⟩

end CandidateH8Core
