import Collatz.Community.Ledger.Row314MarkedIssuerSparseCut

namespace CollatzConjecture.Row314BoardB19Physical

open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Base)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private segment labels from Collatz.Community.Ledger.Row314MarkedIssuerSparseCut

theorem lower_clock (z : ℕ) :
    shortcutStep^[9] (11570+32768*z) = 1831+5184*z :=
  segment 9 11570 32768 64 1831 5184 z (by decide) (by decide) (by decide)

theorem upper_clock (z : ℕ) :
    shortcutStep^[15] (9*(11570+32768*z)-1) = 2317+6561*z := by
  rw [show 9*(11570+32768*z)-1 = 104129+294912*z by omega]
  exact segment 15 104129 294912 9 2317 6561 z (by decide) (by decide) (by decide)

/-- At a mixed minimum the original Sparse prior funds both actual orbit endpoints. -/
theorem impossible {h b : ℕ} (gd : Guard h) (res : Base Extra h) (phase : h%8=7)
    (funded : ∀ x : ℕ, 0<x → 393218*x≤b → ReachesOne x)
    (z : ℕ) (hs : parent h=11570+32768*z) (hb : b=82944*parent h+75538) : False := by
  have buyer : b=959737618+2717908992*z := by rw [hb,hs]; omega
  have lo := funded (1831+5184*z) (by omega) (by omega)
  have hi := funded (2317+6561*z) (by omega) (by omega)
  apply Row314RelayCrown.block gd res phase
  · rw [hs]
    exact (labels 9 _).mpr ((lower_clock z).symm ▸ lo)
  · rw [hs]
    exact (labels 15 _).mpr ((upper_clock z).symm ▸ hi)

#print axioms lower_clock
#print axioms upper_clock
#print axioms impossible
end CollatzConjecture.Row314BoardB19Physical
