import Collatz.Community.Ledger.PureFixedHelperEarly

namespace CollatzConjecture.PureFixedHelperNext
open Function MixedLateSquare TriplingNineStackedThree PureFixedHelperEarly
open private certify from Collatz.Community.Ledger.PureFixedHelperEarly
open private label from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 6000
set_option maxRecDepth 160000
set_option maxHeartbeats 22000000

private theorem row16 : Cycles 16 := certify 16 1984 1327 1 6 (by decide +kernel) (by decide +kernel)
private theorem row17 : Cycles 17 := certify 17 2050 1453 5 7 (by decide +kernel) (by decide +kernel)
private theorem row18 : Cycles 18 := certify 18 2196 1462 6 1 (by decide +kernel) (by decide +kernel)
private theorem row19 : Cycles 19 := certify 19 2205 1470 0 3 (by decide +kernel) (by decide +kernel)
private theorem row20 : Cycles 20 := certify 20 2213 1653 2 3 (by decide +kernel) (by decide +kernel)
private theorem row21 : Cycles 21 := certify 21 2391 1661 4 5 (by decide +kernel) (by decide +kernel)
private theorem row22 : Cycles 22 := certify 22 2399 1669 6 7 (by decide +kernel) (by decide +kernel)
private theorem row23 : Cycles 23 := certify 23 2472 1678 0 1 (by decide +kernel) (by decide +kernel)
private theorem row24 : Cycles 24 := certify 24 2480 1755 2 1 (by decide +kernel) (by decide +kernel)
private theorem row25 : Cycles 25 := certify 25 2488 1763 4 3 (by decide +kernel) (by decide +kernel)
private theorem row26 : Cycles 26 := certify 26 2685 1912 6 7 (by decide +kernel) (by decide +kernel)
private theorem row27 : Cycles 27 := certify 27 2694 1921 0 1 (by decide +kernel) (by decide +kernel)
private theorem row28 : Cycles 28 := certify 28 2794 1929 3 3 (by decide +kernel) (by decide +kernel)
private theorem row29 : Cycles 29 := certify 29 2802 2041 5 2 (by decide +kernel) (by decide +kernel)
private theorem row30 : Cycles 30 := certify 30 3074 2049 3 4 (by decide +kernel) (by decide +kernel)
private theorem row31 : Cycles 31 := certify 31 3082 2107 5 7 (by decide +kernel) (by decide +kernel)

private theorem rows (i : Fin 16) : Cycles (16+i.val) := by
  fin_cases i
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31

theorem convergesThrough (t : ℕ) (small : t<32) : Cycles t := by
  by_cases early : t<16
  · exact PureFixedHelperEarly.converges t early
  · let i : Fin 16 := ⟨t-16, by omega⟩
    have h : 16+i.val=t := by dsimp [i]; omega
    simpa only [h] using rows i

/-- The same row-303 helper supplies both strictly cheaper contact orbits. -/
theorem fixedHelperOfCycles (t : ℕ) (cycles : Cycles t) :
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
  obtain ⟨l,u,L,U⟩ := cycles
  refine ⟨by decide,size,normal.1,normal.2,?_,?_,l,u,?_,?_⟩
  · rw [fees.1,original]
    omega
  · rw [fees.2,successor]
    omega
  · exact L.trans (by decide +kernel : shortcutStep^[59] 91=1).symm
  · exact U.trans (by decide +kernel : shortcutStep^[29] (9*91-1)=1).symm

/-- The two actual parent orbits agree for every shortcut-invariant predicate. -/
theorem comparisonThrough (t : ℕ) (small : t<32) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) : P (source t) ↔ P (9*source t-1) := by
  obtain ⟨l,u,L,U⟩ := convergesThrough t small
  have lo := label inv l (source t)
  have hi := label inv u (9*source t-1)
  rw [L] at lo
  rw [U] at hi
  exact lo.trans hi.symm

#print axioms convergesThrough
#print axioms fixedHelperOfCycles
#print axioms comparisonThrough
end CollatzConjecture.PureFixedHelperNext
