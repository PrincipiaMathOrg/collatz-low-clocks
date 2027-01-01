import Collatz.Community.Ledger.ResidueUnion817Core

/- Original-price support at t = 817 mod 2048 and
   the union t = 817 mod 1024 (lean-2d52221441b1),
   second staged slice. Parity decomposition of the
   union class into the two sibling classes mod 2048.
   NOT established here: the 1413-helper replay, the
   Below -> Q implication at B, or transfer to the
   current rank with guards. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.ResidueUnion817ParityCore

/-- Every member of the union class t = 817 + 1024w
    lies in exactly one sibling class: w even gives
    t = 817 + 2048z, w odd gives t = 1841 + 2048z. -/
theorem union_parity (w : ℕ) :
    (∃ z, 817 + 1024 * w = 817 + 2048 * z) ∨
      (∃ z, 817 + 1024 * w = 1841 + 2048 * z) := by
  rcases Nat.even_or_odd w with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact Or.inl ⟨z, by omega⟩
  · exact Or.inr ⟨z, by omega⟩

/-- Conversely both sibling classes lie in the union:
    817 + 2048z = 817 + 1024*(2z) and
    1841 + 2048z = 817 + 1024*(2z+1). -/
theorem siblings_in_union (z : ℕ) :
    817 + 2048 * z = 817 + 1024 * (2 * z) ∧
      1841 + 2048 * z = 817 + 1024 * (2 * z + 1) := by
  constructor <;> ring

/-- Residues: union members are 817 mod 1024 and odd;
    sibling members are 817 resp. 1841 mod 2048. -/
theorem union_residues (w z : ℕ) :
    (817 + 1024 * w) % 1024 = 817 ∧
      Odd (817 + 1024 * w) ∧
      (817 + 2048 * z) % 2048 = 817 ∧
      (1841 + 2048 * z) % 2048 = 1841 := by
  refine ⟨by omega, ⟨408 + 512 * w, by ring⟩, by omega, by omega⟩

/-- The two sibling classes are disjoint: no t is
    both 817 and 1841 mod 2048, since the residues
    differ. Hence the parity split is a partition. -/
theorem siblings_disjoint {z₁ z₂ : ℕ} :
    817 + 2048 * z₁ ≠ 1841 + 2048 * z₂ := by
  omega

/-- Density bookkeeping at the class level: the union
    class has one residue mod 1024, each sibling one
    residue mod 2048, and 1/1024 = 1/2048 + 1/2048.
    This is class arithmetic only; it does not prove
    support at original prices. -/
theorem class_density :
    (1 : ℚ) / 1024 = 1 / 2048 + 1 / 2048 ∧
      (817 : ℕ) < 1024 ∧ (1841 : ℕ) < 2048 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Composition interface: parity decomposition plus
    sibling support and rank transfer giving union
    support, as caller hypotheses. The helper replay,
    Below -> Q, and guarded transfer are NOT proved
    here. -/
theorem union_package {siblings transfer union : Prop}
    (hs : siblings) (ht : siblings → transfer)
    (hu : transfer → union) : union :=
  hu (ht hs)

end CollatzConjecture.ResidueUnion817ParityCore
