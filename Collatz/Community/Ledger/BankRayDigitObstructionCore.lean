import Collatz.Community.Ledger.SingleRankDensityCore

/- BankRay three-digit obstruction
   (lean-abd4dc6d781e), staged core. Exact mod-27
   residue arithmetic and obstruction interface for
   every shell parameter. NOT established here:
   BankShellScan / BankRayDensity.U definitions,
   the accepted-entry check (e >= 3 and code set),
   normalized multiplication / slope unit facts, or
   the owner progression exhibition. Collatz is not
   proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.BankRayDigitObstructionCore

/-- The accepted BankRay code residues mod 27. -/
def CodeResidue (n : ℕ) : Prop :=
  n % 27 = 1 ∨ n % 27 = 2 ∨ n % 27 = 5 ∨
  n % 27 = 7 ∨ n % 27 = 8 ∨ n % 27 = 11 ∨
  n % 27 = 14 ∨ n % 27 = 16 ∨ n % 27 = 17 ∨
  n % 27 = 19 ∨ n % 27 = 20 ∨ n % 27 = 22 ∨
  n % 27 = 23 ∨ n % 27 = 25 ∨ n % 27 = 26

/-- The three obstructed residues are not codes. -/
theorem forbidden_not_code {n : ℕ}
    (h : n % 27 = 4 ∨ n % 27 = 10 ∨ n % 27 = 13) :
    ¬ CodeResidue n := by
  unfold CodeResidue
  omega

/-- Every unit residue mod 27 is a code or one of
    the three obstructed residues: the non-code
    units are exactly {4, 10, 13}. -/
theorem unit_classification {n : ℕ} (h : n % 3 ≠ 0) :
    CodeResidue n ∨
      (n % 27 = 4 ∨ n % 27 = 10 ∨ n % 27 = 13) := by
  unfold CodeResidue
  omega

/-- All six unit residues mod 9 occur among codes. -/
theorem codes_cover_mod9 :
    (∃ n, CodeResidue n ∧ n % 9 = 1) ∧
    (∃ n, CodeResidue n ∧ n % 9 = 2) ∧
    (∃ n, CodeResidue n ∧ n % 9 = 4) ∧
    (∃ n, CodeResidue n ∧ n % 9 = 5) ∧
    (∃ n, CodeResidue n ∧ n % 9 = 7) ∧
    (∃ n, CodeResidue n ∧ n % 9 = 8) := by
  exact ⟨⟨1, Or.inl rfl, rfl⟩,
    ⟨2, Or.inr (Or.inl rfl), rfl⟩,
    ⟨22, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl))))))))))), rfl⟩,
    ⟨14, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl)))))), rfl⟩,
    ⟨7, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩,
    ⟨8, Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))), rfl⟩⟩

/-- Shell fraction arithmetic: 15 code residues and
    3 obstructed residues among 18 units mod 27, so
    the obstructed share is exactly 1/6. -/
theorem shell_fraction :
    15 + 3 = 18 ∧ (3 : ℚ) / 18 = 1 / 6 ∧
    (15 : ℚ) / 18 = 5 / 6 := by
  norm_num

/-- Obstruction interface, for every owner/shell:
    if membership in U forces a code residue
    (caller hypothesis, the accepted-entry check),
    an obstructed residue excludes membership. -/
theorem obstruction {α : Type} {U : α → Prop}
    {code : α → ℕ}
    (h : ∀ x, U x → CodeResidue (code x))
    {x : α}
    (hbad : code x % 27 = 4 ∨ code x % 27 = 10 ∨
      code x % 27 = 13) :
    ¬ U x :=
  fun hx => forbidden_not_code hbad (h x hx)

/-- The three owner progressions are pairwise
    disjoint at the residue level, for every x. -/
theorem progressions_disjoint (x : ℕ) :
    ¬ (x % 27 = 4 ∧ x % 27 = 10) ∧
    ¬ (x % 27 = 4 ∧ x % 27 = 13) ∧
    ¬ (x % 27 = 10 ∧ x % 27 = 13) := by
  omega

/-- Depth interface: accepted entries have e >= 3
    (caller hypothesis); then e - 3 + 3 = e and the
    three inspected digits sit inside the depth. -/
theorem depth_interface {e : ℕ} (h : 3 ≤ e) :
    e - 3 + 3 = e ∧ 3 ≤ e := by
  omega

end CollatzConjecture.BankRayDigitObstructionCore
