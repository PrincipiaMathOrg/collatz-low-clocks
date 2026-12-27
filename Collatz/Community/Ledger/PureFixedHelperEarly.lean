import Collatz.Community.Ledger.PureLaterRankTransfer
import Collatz.Community.Ledger.PureEvenRow303Price

namespace CollatzConjecture.PureFixedHelperEarly
open Function MixedLateSquare TriplingNineStackedThree PureWideAffineEval
open private label from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 5000
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

def Cycles (t : ℕ) : Prop :=
  ∃ l u : ℕ, shortcutStep^[l] (source t)=1 ∧ shortcutStep^[u] (9*source t-1)=1

private theorem certify (t l u a b : ℕ)
    (lo : shortcutStep^[a] (wide l (source t))=1)
    (hi : shortcutStep^[b] (wide u (9*source t-1))=1) : Cycles t := by
  rw [wide_eq, PurePackedSteps.steps_eq, ←iterate_add_apply] at lo hi
  exact ⟨a+8*l,b+8*u,lo,hi⟩

private theorem row0 : Cycles 0 := certify 0 847 594 2 2 (by decide +kernel) (by decide +kernel)
private theorem row1 : Cycles 1 := certify 1 964 594 7 6 (by decide +kernel) (by decide +kernel)
private theorem row2 : Cycles 2 := certify 2 973 722 1 4 (by decide +kernel) (by decide +kernel)
private theorem row3 : Cycles 3 := certify 3 1101 760 5 2 (by decide +kernel) (by decide +kernel)
private theorem row4 : Cycles 4 := certify 4 1140 784 0 6 (by decide +kernel) (by decide +kernel)
private theorem row5 : Cycles 5 := certify 5 1260 814 3 0 (by decide +kernel) (by decide +kernel)
private theorem row6 : Cycles 6 := certify 6 1268 896 5 6 (by decide +kernel) (by decide +kernel)
private theorem row7 : Cycles 7 := certify 7 1371 948 3 0 (by decide +kernel) (by decide +kernel)
private theorem row8 : Cycles 8 := certify 8 1554 986 3 6 (by decide +kernel) (by decide +kernel)
private theorem row9 : Cycles 9 := certify 9 1562 1030 5 7 (by decide +kernel) (by decide +kernel)
private theorem row10 : Cycles 10 := certify 10 1639 1039 5 1 (by decide +kernel) (by decide +kernel)
private theorem row11 : Cycles 11 := certify 11 1647 1047 7 3 (by decide +kernel) (by decide +kernel)
private theorem row12 : Cycles 12 := certify 12 1797 1215 3 4 (by decide +kernel) (by decide +kernel)
private theorem row13 : Cycles 13 := certify 13 1805 1214 5 2 (by decide +kernel) (by decide +kernel)
private theorem row14 : Cycles 14 := certify 14 1867 1229 3 0 (by decide +kernel) (by decide +kernel)
private theorem row15 : Cycles 15 := certify 15 1925 1319 6 4 (by decide +kernel) (by decide +kernel)

theorem converges (t : ℕ) (small : t<16) : Cycles t := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin 16, i.val=t := ⟨⟨t,small⟩,rfl⟩
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15

/-- The same row-303 helper supplies both strictly cheaper contact orbits. -/
theorem fixedHelper (t : ℕ) (small : t<16) :
    0<91 ∧ 4*91<source t ∧
    MersenneFiveWords.normal 91 ∧ 91%9=1 ∧
    EvenCoverActualParent.W 91<EvenCoverActualParent.W (source t) ∧
    ThreeHeightSixRank.W 91<ThreeHeightSixRank.W (source t) ∧
    ∃ l u : ℕ, shortcutStep^[l] (source t)=shortcutStep^[59] 91 ∧
      shortcutStep^[u] (9*source t-1)=shortcutStep^[29] (9*91-1) := by
  have a : 812≤exponent t := by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a; omega
  have base : (2:ℕ)^812≤2^(exponent t) := Nat.pow_le_pow_right (by decide) a
  have parent : source t=2^(exponent t)-12 := by
    unfold source MixedBundleTrajectory.B exponent
    rw [Nat.mul_one]
  have numerical : 4*91+12<(2:ℕ)^812 := by decide +kernel
  have size : 4*91<source t := by omega
  have normal := PureEvenRow303Price.donorRowOf 91 (by decide) (by decide) (by decide)
  have fees := PureEvenRow303Price.bothFeesOf 91 (by decide) (by decide) (by decide)
    (by unfold Zero81RankPurchases.Safe ThreeHeightFourNineRank.Nine; decide +kernel)
  have original : EvenCoverActualParent.W (source t)=81000*source t := by
    rw [PureCurrentIndices.shape t]
    exact HeightThreeNormalForm.price (PureCurrentIndices.centre t)
  have successor : ThreeHeightSixRank.W (source t)=4617*source t := by
    rw [PureCurrentIndices.shape t]
    exact SuccessorExactEvenGate.callerPrice (PureCurrentIndices.centre t)
  obtain ⟨l,u,L,U⟩ := converges t small
  refine ⟨by decide,size,normal.1,normal.2,?_,?_,l,u,?_,?_⟩
  · rw [fees.1,original]
    omega
  · rw [fees.2,successor]
    omega
  · exact L.trans (by decide +kernel : shortcutStep^[59] 91=1).symm
  · exact U.trans (by decide +kernel : shortcutStep^[29] (9*91-1)=1).symm

/-- The two actual parent orbits agree for every shortcut-invariant predicate. -/
theorem comparison (t : ℕ) (small : t<16) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) : P (source t) ↔ P (9*source t-1) := by
  obtain ⟨l,u,L,U⟩ := converges t small
  have lo := label inv l (source t)
  have hi := label inv u (9*source t-1)
  rw [L] at lo
  rw [U] at hi
  exact lo.trans hi.symm

#print axioms converges
#print axioms fixedHelper
#print axioms comparison
end CollatzConjecture.PureFixedHelperEarly
