import Collatz.Community.Ledger.OddodBelowComposition

/-! Companion (lean-e):
the single-creation criterion B = 1 mod 9 and 3^6 | 32B - 5 is a
single residue class B = 433 mod 729 (density 1/729 in B), and that
class alone implies ODDOD then 6 O steps land below 4B - 1.
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodResidueClass

open CollatzConjecture.OddodPattern CollatzConjecture.OddodBelowComposition

/-- The criterion is one residue class modulo `729 = 3^6`. -/
theorem criterion_iff_residue {B : ℕ} :
    (B % 9 = 1 ∧ 3 ^ 6 ∣ 32 * B - 5) ↔ B % 729 = 433 := by
  constructor
  · rintro ⟨h9, k, hk⟩
    omega
  · intro h
    refine ⟨by omega, ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, B = 729 * q + 433 := ⟨B / 729, by omega⟩
    refine ⟨32 * q + 19, ?_⟩
    rw [hq]
    have h1 : 32 * (729 * q + 433) - 5 = 729 * (32 * q + 19) := by
      have h2 : 32 * (729 * q + 433) = 729 * (32 * q + 19) + 5 := by ring
      omega
    rw [h1]
    ring

/-- Consumer form: the residue class alone gives the below bound. -/
theorem residue_below {B : ℕ} (h : B % 729 = 433) :
    oIter 6 (dStep (oStep (dStep (dStep (oStep (9 * B - 1)))))) < 4 * B - 1 := by
  have hcrit := criterion_iff_residue.mpr h
  exact (oddod_then_oIter_below (le_refl 6) (by omega) hcrit.1 hcrit.2).2.2

end CollatzConjecture.OddodResidueClass
