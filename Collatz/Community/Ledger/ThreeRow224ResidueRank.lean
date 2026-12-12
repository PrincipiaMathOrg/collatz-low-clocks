import Collatz.Community.Ledger.ThreeRow224Height27
import Collatz.Community.Ledger.TriplingNineStackedThreeRankChange

/-! # Row 224 from height 27 at the residue rank

Every such source has index `k = 1 + 16*v`. Its two row-303 parents have
indices `3 + 32*v` and `3 + 24*v`, so each receives multiplier 81.
The source multiplier is at least 81, which pays both strict comparisons.
-/

namespace CollatzConjecture.ThreeRow224ResidueRank

open TriplingNineStackedThree

private theorem index_form {k j n : ℕ} (hj : 7 ≤ j) (equation : 56+72*k=2^j*n) :
    ∃ v : ℕ, k=1+16*v := by
  obtain ⟨s,rfl⟩ : ∃ s, j=s+7 := ⟨j-7,by omega⟩
  rw [show (2:ℕ)^(s+7)*n=128*(2^s*n) by ring] at equation
  exact ⟨k/16,by omega⟩

private theorem buy_parent {P : ℕ → Prop} {k d i : ℕ}
    (below : TriplingAgreementBelowWith residueRank P (244+288*k))
    (index : d=91+144*i) (phase : i%8=3) (smaller : d<244+288*k) :
    P d ↔ P (9*d-1) := by
  have parent_price : residueRank d=81*d := by
    rw [index,residueRank_303,ite_eq_right (by omega : i%8≠5)]
  have source_floor : 81*(244+288*k)≤residueRank (244+288*k) := by
    rw [residueRank_224]
    split <;> omega
  apply below d (by omega) (by omega)
  rw [parent_price]
  omega

/-- Both row-303 comparisons are strictly affordable at the same caller for
every factorization of height at least 27. -/
theorem q224_from27_residue {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k j n : ℕ) (hj : 27 ≤ j)
    (equation : 56 + 72*k = 2^j*n)
    (below : TriplingAgreementBelowWith
      TriplingNineStackedThree.residueRank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  obtain ⟨v,hk⟩ := index_form (by omega : 7≤j) equation
  have lower := buy_parent (d:=307+216*k) (i:=3+24*v) below (by omega) (by omega) (by omega)
  have upper := buy_parent (d:=235+288*k) (i:=3+32*v) below (by omega) (by omega) (by omega)
  apply (ThreeSourceNormalForms.src224 hp k j n (by omega) equation).mpr
  have lo := (ThreeRow224Height27.ladder307 hp k j n hj equation).mp lower
  have hi := (ThreeRow224Height27.ladder235 hp k j n (by omega) equation).mp upper
  exact lo.symm.trans hi

#print axioms q224_from27_residue

end CollatzConjecture.ThreeRow224ResidueRank
