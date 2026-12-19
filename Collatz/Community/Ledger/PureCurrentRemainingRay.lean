import Collatz.Community.Ledger.PureMaskObstruction
import Collatz.Community.Ledger.PureCurrentResidualRank
namespace CollatzConjecture.PureCurrentRemainingRay
open MixedLateSquare PureCurrentIndices PureCurrentSeedBook
open private clash from Collatz.Community.Ledger.PureCurrentResidualRank
set_option maxHeartbeats 1200000

theorem outside_mask (t : ℕ) : ¬HeightThreeResidualRank.covered (2*centre t) := by
  rintro ⟨n,j,large,eq,mask⟩
  have same : centre t=j := by omega
  rw [←same] at mask
  exact PureMaskObstruction.all t n (by omega) mask

theorem seed_iff (t : ℕ) :
    PureCurrentResidualRank.covered (2*centre t) ↔ ∃ v : Fin 12, t=(cases v).1 := by
  constructor
  · rintro ⟨v,q,eq⟩
    obtain ⟨z,ord⟩:=PureCurrentResidualRank.exact_order v q
    have same : 244+288*PureCurrentResidualRank.index v q+12=source t+12 := by
      rw [←eq,shape t];ring
    rw [same,PureMaskObstruction.base] at ord
    have equal : 2^(exponent t)*(2*0+1)=2^(exponent (cases v).1)*(2*z+1) := by simpa using ord
    refine ⟨v,?_⟩
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · exact clash (by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega) equal
    · exact clash (by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega) equal.symm
  · rintro ⟨v,rfl⟩
    exact ⟨v,0,by simp [PureCurrentResidualRank.index]⟩

/-- Intersecting the two masks in the current rank criterion with the pure ray
leaves precisely the twelve listed indices on the covered side. -/
theorem covered_iff (t : ℕ) :
    (HeightThreeResidualRank.covered (2*centre t) ∨ PureCurrentResidualRank.covered (2*centre t)) ↔
      ∃ v : Fin 12, t=(cases v).1 := by
  rw [or_iff_right (outside_mask t),seed_iff]

theorem unlisted {t : ℕ} (other : ∀ v : Fin 12,t≠(cases v).1) :
    (¬2^8∣56+72*(2*centre t)) ∧ ¬HeightThreeResidualRank.covered (2*centre t) ∧
      ¬PureCurrentResidualRank.covered (2*centre t) := by
  refine ⟨HeightThreeResidualRank.old_duty _,outside_mask t,?_⟩
  intro yes
  obtain ⟨v,same⟩:=(seed_iff t).1 yes
  exact other v same

#print axioms covered_iff
#print axioms unlisted
end CollatzConjecture.PureCurrentRemainingRay
