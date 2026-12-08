import Collatz.Ledger.TriplingJointReturnClosure
import Collatz.Ledger.TriplingChargedInterval64
import Collatz.Ledger.TriplingDepthThreeMixedReturn
import Collatz.Ledger.TriplingResonantPhaseThreeInterval
import Collatz.Ledger.TriplingResonantPhaseThreeOddInterval
import Collatz.Ledger.TriplingResonantPhaseThreePairedRuns
import Collatz.Ledger.TriplingResonantPhaseThreeEvenLift
import Collatz.Ledger.TriplingResonantPhaseThreeBlockedMixed
import Collatz.Ledger.TriplingContractingInterval
import Collatz.Ledger.TriplingContractingHalvedInterval
import Collatz.Ledger.TriplingLowClockIntervalDonor
import Collatz.Ledger.TriplingClockSeventeenInterval
import Collatz.Ledger.TriplingClockSeventeenOppositeReserve
import Collatz.Ledger.TriplingTernaryIntervalMixer
import Collatz.Ledger.TriplingTernaryIntervalRetime
import Collatz.Ledger.TriplingTernaryIntervalLowerReplay
import Collatz.Ledger.TriplingSeparatedOddMixer
import Collatz.Ledger.TriplingSeparatedPhaseTwoRecursion
import Collatz.Ledger.TriplingSeparatedPhaseTwoThirdReplay
import Collatz.Ledger.TriplingPaidCofactorReferenceInterval
import Collatz.Ledger.TriplingPhaseSixSignedDrop
import Collatz.Ledger.TriplingSignedIntervalAnchor
import Collatz.Ledger.TriplingPhaseSixMinusTwentyFive
import Collatz.Ledger.TriplingClockTwoOddCycleAdjacentFree
import Collatz.Ledger.TriplingSixGapAdjacent
import Collatz.Ledger.TriplingGapTwoPaidQuarter
import Collatz.Ledger.TriplingSharedEvenSixGap
import Collatz.Ledger.TriplingPhaseTwoPairedSixteen
import Collatz.Ledger.TriplingPhaseTwoPairedEighteen
import Collatz.Ledger.TriplingOrdinaryOddRunInterval
import Collatz.Ledger.TriplingSignedOddRunInterval
import Collatz.Ledger.TriplingPositiveOffsetSignedFold
import Collatz.Ledger.TriplingPositiveOffsetSignedDepthFold
import Collatz.Ledger.TriplingPairedRetimedOddRun
import Collatz.Ledger.TriplingPhaseThreePowerFiveReturn
import Collatz.Community.Ledger.ClockTwo4510ResidualTSevenModNine
import Collatz.Community.Ledger.ClockTwo4510SignedReturn55
import Collatz.Community.Ledger.TriplingClockThirteenPhaseTwoClockFive
import Collatz.Community.Ledger.TriplingClockThirteenAffineFifteen
import Collatz.Community.Ledger.TriplingClockThirteenAffineTwelve
import Collatz.Community.Ledger.TriplingClockThirteenAffineTwelveMinusCharge
import Collatz.Community.Ledger.TriplingWholeClockTwentyOne
import Collatz.Community.Ledger.TriplingClockTwentyBands

namespace CollatzConjecture

def TriplingKolpakovClockTwoCovered (b : ℕ) : Prop :=
  ∃ t : ℕ, b = 4510 + 1179648 * t ∧
    ((t % 9 = 7 ∧ t % 4782969 ≠ 896533 ∧ t % 4782969 ≠ 2639077) ∨
      ∃ k m : ℕ, 111842 + 29229255 * t = 64 ^ k * (8 + 16 * m))

theorem triplingAgreement_of_kolpakovClockTwoCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingKolpakovClockTwoCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨t, rfl, hgate | hsigned⟩ := h
  · obtain ⟨ht, hOne, hNeg⟩ := hgate
    exact ClockTwo4510ResidualTSevenModNine.clockTwo4510ResidualTSevenModNineTwoGateTransfer
      hp hW t ht hOne hNeg hbelow
  · obtain ⟨k, m, hshell⟩ := hsigned
    exact ClockTwo4510SignedReturn55.clockTwo4510Signed55OriginalRankAcrossAllDepths
      hp hW t k m hshell hbelow

def TriplingClockThirteenAffineCovered (b : ℕ) : Prop :=
  (∃ d u v : ℕ, 3 ≤ d ∧ b = 2 ^ d * u ∧ 3 ^ (d + 2) * u = 1 + 2 ^ 13 * v ∧ Odd v ∧
    (((b % 243 = 136 ∧ (4 * b) % 129140163 ≠ 58 ∧ (4 * b) % 129140163 ≠ 129139735) ∨
      (b % 243 = 163 ∧ (8 * b) % 129140163 ≠ 89 ∧ (8 * b) % 129140163 ≠ 129139766)) ∨
     (b % 6561 = 3727 ∧ TriplingClockThirteenAffineTwelve.helper b % 4782969 ≠ 1 ∧
       TriplingClockThirteenAffineTwelve.helper b % 4782969 ≠ 4782952) ∨
     ((d = 30 ∨ d = 33 ∨ d = 39) ∧ b % 3486784401 = 2424404764))) ∨
  (∃ d u v k : ℕ, 1 ≤ d ∧ b = 2 ^ d * u ∧ b = 685522 + 1062882 * k ∧
    Odd v ∧ 3 ^ (d + 3) * u = 1 + 2 ^ 13 * v ∧
    (190207 + 294912 * k) % 4782969 ≠ 1 ∧ (190207 + 294912 * k) % 4782969 ≠ 4782952)

theorem triplingAgreement_of_clockThirteenAffineCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockThirteenAffineCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  rcases h with ⟨d, u, v, hd, hb, hphysical, hodd, hband⟩ | ⟨d, u, v, k, hd, hb, hray, hodd, hphysical, h1, h17⟩
  · rcases hband with hfive | ⟨htwelve, h1, h17⟩ | ⟨hdepth, hminus⟩
    · exact TriplingClockThirteenPhaseTwoClockFive.phaseTwoClockFiveBands hp hW hd hb hphysical hodd hfive hbelow
    · exact TriplingClockThirteenAffineTwelve.phaseTwoAffineTwelve hp hW hd hb hphysical hodd htwelve h1 h17 hbelow
    · rcases hdepth with rfl | rfl | rfl
      · exact TriplingClockThirteenAffineTwelveMinusCharge.entire30Phase2Residue2424404764
          hp hW hb hphysical hodd hminus hbelow
      · exact TriplingClockThirteenAffineTwelveMinusCharge.entire33Phase2Residue2424404764
          hp hW hb hphysical hodd hminus hbelow
      · exact TriplingClockThirteenAffineTwelveMinusCharge.entire39Phase2Residue2424404764
          hp hW hb hphysical hodd hminus hbelow
  · exact TriplingClockThirteenAffineFifteen.triplingClockThirteenPhaseThreeAffineFifteen hp hW
      hd hb hray hodd hphysical h1 h17 hbelow

def TriplingOrdinaryIntervalCovered (b : ℕ) : Prop :=
  ∃ d D g k r u v y : ℕ, b = 2 ^ d * u ∧ 7 ≤ d ∧ 2 ≤ g ∧
    (D = d + 2 ∨ D = d + 3) ∧ Odd v ∧ 3 ^ D * u = 1 + 2 ^ g * v ∧
    3 * v + 1 = 2 ^ (k + 1) * y ∧ TriplingLowClockIntervalFits 38 d D g k r

def TriplingClockTwentyOneCovered (b : ℕ) : Prop :=
  ∃ d D u v : ℕ, d ≤ 39 ∧ b = 2 ^ d * u ∧ (D = d + 2 ∨ D = d + 3) ∧
    Odd v ∧ 3 ^ D * u = 1 + 2 ^ 21 * v

def TriplingClockTwentyBandsCovered (b : ℕ) : Prop :=
  ∃ d D u v : ℕ, b = 2 ^ d * u ∧ ((D = d + 2 ∧ d ≤ 28) ∨ (D = d + 3 ∧ d ≤ 25)) ∧
    (d ≠ 0 ∨ D ≠ 2) ∧ Odd v ∧ 3 ^ D * u = 1 + 2 ^ 20 * v

theorem triplingAgreement_of_ordinaryIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (h : TriplingOrdinaryIntervalCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, g, k, r, u, v, y, rfl, hd, hg, hphase, hv, hshape, hsteps, hfit⟩ := h
  have hWb := (extendedTriplingWeight_ge (2 ^ d * u)).trans (hW.1 (2 ^ d * u))
  exact triplingAgreement_of_ordinarySecondaryInterval hp
    (fun n hn hsmall => TriplingInitialInterval38.initial_interval hp hW hbelow hn
      (hsmall.trans_le hWb))
    ((show 38 < (2 : ℕ) ^ 7 by decide).trans_le (Nat.pow_le_pow_right (by decide) hd))
    hg hphase hv hshape hsteps hfit

def TriplingReplayedIntervalCovered (b : ℕ) : Prop :=
  TriplingDepthThreeMixedReturnCovered b ∨ TriplingResonantPhaseThreeIntervalCovered b ∨
    TriplingResonantPhaseThreeOddIntervalCovered b ∨ TriplingPhaseThreePairedRunCovered b ∨
    TriplingPhaseThreeEvenLiftCovered b ∨ TriplingPhaseThreeBlockedMixedCovered b ∨
    TriplingClockFourPhaseThreePowerFiveCovered b ∨ TriplingPhaseThreeEvenHalvedCovered b ∨
    TriplingLowClockContractingHalvedCovered b ∨
    TriplingLowClockContractingIntervalCovered b ∨ TriplingLowSecondaryWidthOneEvenIntervalCovered b ∨
    TriplingOrdinaryIntervalCovered b ∨ TriplingOrdinaryOddRunIntervalCovered b ∨ TriplingSignedOddRunIntervalCovered b ∨
    TriplingShiftedOddRunIntervalCovered b ∨ TriplingShiftedOddRunDepthIntervalCovered b ∨
    TriplingPairedRetimedOddRunCovered b ∨
    TriplingClockSeventeenUniformCovered b ∨ TriplingTernaryIntervalCovered b ∨
    TriplingTernaryIntervalRetimeCovered b ∨ TriplingTernaryIntervalPhaseTwoLowerCovered b ∨
    TriplingSeparatedOddMixerCovered b ∨ TriplingSeparatedPhaseTwoRecursiveCovered b ∨
    TriplingSeparatedPhaseTwoThirdCovered b ∨ TriplingClockThirteenAffineCovered b ∨
    TriplingLowClockPaidCofactorIntervalCovered b ∨ TriplingPhaseThreeSecondCofactorIntervalCovered b ∨
    TriplingPhaseSixMinusOneDropCovered b ∨ TriplingPhaseSixShortShiftCovered b ∨
    TriplingPhaseSixAnchoredIntervalCovered b ∨ TriplingPhaseSixMinus25CycleCovered b ∨
    TriplingKolpakovClockTwoCovered b ∨ TriplingClockTwoOddCycleMixedCovered b ∨
    TriplingClockTwoOddCycleAdjacentCovered b ∨ TriplingClockTwoOddCycleAdjacentEvenFreeCovered b ∨
    TriplingClockTwoOddCycleAdjacentOppositeCovered b ∨
    TriplingSixGapAdjacentCovered b ∨ TriplingSixGapAdjacentQuarterCovered b ∨
    TriplingClockTwoOddCycleAdjacentQuarterCovered b ∨ TriplingSharedEvenSixGapCovered b ∨
    TriplingPhaseTwoPairedSixteenCovered b ∨ TriplingPhaseTwoPairedEighteenCovered b ∨
    TriplingClockTwentyBandsCovered b ∨ TriplingClockTwentyOneCovered b ∨
    ∃ d u v : ℕ, 20 ≤ d ∧ b = 2 ^ d * u ∧ 0 < u ∧ Odd v ∧ 3 ^ (d + 2) * u = 1 + 2 ^ 17 * v

theorem triplingAgreement_of_replayedIntervalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingReplayedIntervalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  rcases h with hmixed | hphase | hodd | hpaired | hlift | hblocked | hpowerFive | hhalved | hentryHalved |
    hentry | hwidth | hordinary | hoddRun | hsignedRun | hshiftedRun | hshiftedDepth | hpairedRetiming |
    hclock17 | hternary | hretime | hlower | hseparated | hrecursive | hthird | hclock13 |
    hcofactor | hcofactorPhaseThree | hphaseSixDrop | hphaseSixShift | hphaseSixAnchor | hphaseSixCycle |
    hkolpakov | hoddCycleMixed | hoddCycleAdjacent | hoddCycleFree | hoddCycleOpposite | hsixGapAdjacent |
    hsixGapQuarter | hoddCycleQuarter | hsharedEvenSixGap | hpairedPhaseTwo | hpairedEighteen |
    ⟨d20, D20, u20, v20, hbase20, hband20, hnoSquare20, hodd20, hphysical20⟩ |
    ⟨d21, D21, u21, v21, hdepth21, hbase21, hphase21, hodd21, hphysical21⟩ |
    ⟨d, u, v, hd, hb, hu, hv, hshape⟩
  · exact triplingAgreement_of_depthThreeMixedReturnCovered hp hW hmixed hbelow
  · exact triplingAgreement_of_resonantPhaseThreeIntervalCovered hp hW hphase hbelow
  · exact triplingAgreement_of_resonantPhaseThreeOddIntervalCovered hp hW hodd hbelow
  · exact triplingAgreement_of_phaseThreePairedRunCovered hp hW hpaired hbelow
  · exact triplingAgreement_of_phaseThreeEvenLiftCovered hp hW hlift hbelow
  · exact triplingAgreement_of_phaseThreeBlockedMixedCovered hp hW hblocked hbelow
  · exact triplingAgreement_of_clockFourPhaseThreePowerFiveCovered hp hW hpowerFive hbelow
  · exact triplingAgreement_of_phaseThreeEvenHalvedCovered hp hW hhalved hbelow
  · exact triplingAgreement_of_lowClockContractingHalvedCovered hp hW hb9 hentryHalved hbelow
  · exact triplingAgreement_of_lowClockContractingIntervalCovered hp hW hb9 hentry hbelow
  · exact triplingAgreement_of_lowSecondaryWidthOneEvenIntervalCovered hp hW hwidth hbelow
  · exact triplingAgreement_of_ordinaryIntervalCovered hp hW hordinary hbelow
  · exact triplingAgreement_of_ordinaryOddRunIntervalCovered hp hW hoddRun hbelow
  · exact triplingAgreement_of_signedOddRunIntervalCovered hp hW hsignedRun hbelow
  · exact triplingAgreement_of_shiftedOddRunIntervalCovered hp hW hshiftedRun hbelow
  · exact triplingAgreement_of_shiftedOddRunDepthIntervalCovered hp hW hshiftedDepth hbelow
  · exact triplingAgreement_of_pairedRetimedOddRunCovered hp hW hpairedRetiming hbelow
  · exact triplingAgreement_of_clockSeventeenUniformCovered hp hW hb9 hclock17 hbelow
  · exact triplingAgreement_of_ternaryIntervalCovered hp hW hternary hbelow
  · exact triplingAgreement_of_ternaryIntervalRetimeCovered hp hW hb9 hretime hbelow
  · exact triplingAgreement_of_ternaryIntervalPhaseTwoLowerCovered hp hW hlower hbelow
  · exact triplingAgreement_of_separatedOddMixerCovered hp hW hseparated hbelow
  · exact triplingAgreement_of_separatedPhaseTwoRecursiveCovered hp hW hrecursive hbelow
  · exact triplingAgreement_of_separatedPhaseTwoThirdCovered hp hW hthird hbelow
  · exact triplingAgreement_of_clockThirteenAffineCovered hp hW hclock13 hbelow
  · exact triplingAgreement_of_lowClockPaidCofactorIntervalCovered hp hW hb9 hcofactor hbelow
  · exact triplingAgreement_of_phaseThreeSecondCofactorIntervalCovered hp hW hcofactorPhaseThree hbelow
  · exact triplingAgreement_of_phaseSixMinusOneDropCovered hp hW hphaseSixDrop hbelow
  · exact triplingAgreement_of_phaseSixShortShiftCovered hp hW hphaseSixShift hbelow
  · exact triplingAgreement_of_phaseSixAnchoredIntervalCovered hp hW hphaseSixAnchor hbelow
  · exact triplingAgreement_of_phaseSixMinus25CycleCovered hp hW hphaseSixCycle hbelow
  · exact triplingAgreement_of_kolpakovClockTwoCovered hp hW hkolpakov hbelow
  · exact triplingAgreement_of_clockTwoOddCycleMixedCovered hp hW hoddCycleMixed hbelow
  · exact triplingAgreement_of_clockTwoOddCycleAdjacentCovered hp hW hoddCycleAdjacent hbelow
  · exact triplingAgreement_of_clockTwoOddCycleAdjacentEvenFreeCovered hp hW hoddCycleFree hbelow
  · exact triplingAgreement_of_clockTwoOddCycleAdjacentOppositeCovered hp hW hoddCycleOpposite hbelow
  · exact triplingAgreement_of_sixGapAdjacentCovered hp hsixGapAdjacent
  · exact triplingAgreement_of_sixGapAdjacentQuarterCovered hp hW hsixGapQuarter hbelow
  · exact triplingAgreement_of_clockTwoOddCycleAdjacentQuarterCovered hp hW hoddCycleQuarter hbelow
  · exact triplingAgreement_of_sharedEvenSixGapCovered hp hW hsharedEvenSixGap hbelow
  · exact triplingAgreement_of_phaseTwoPairedSixteenCovered hp hW hpairedPhaseTwo hbelow
  · exact triplingAgreement_of_phaseTwoPairedEighteenCovered hp hW hpairedEighteen hbelow
  · subst b
    exact TriplingClockTwentyBands.clockTwentyBandsAtCompatibleRank
      hp hW hband20 hphysical20 hodd20 hb9 hnoSquare20 hbelow
  · subst b
    exact TriplingWholeClockTwentyOne.triplingAgreementEntireUpperClockTwentyOne
      hp hW hdepth21 hphase21 hb9 hodd21 hphysical21 hbelow
  · exact triplingAgreement_of_clockSeventeenDeepInterval hp hW hd hb hb9 hu hv hshape hbelow

/-- The joint induction only needs the residual comparisons whose parent
budget does not already pay for the two interval entries. -/
theorem collatz_of_jointReturnIntervalComplementWith {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) (hge : ∀ b, shallowAdaptiveTriplingWeight b ≤ W b)
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → ¬ TriplingReplayedIntervalCovered b →
      W b ≤ 64 * (4 * b - 1) → TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1))) (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_jointReturnComplementWith hW hge ?_ n hn
  intro b hb hb9 hshallow hremaining hbelow
  by_cases hprice : 64 * (4 * b - 1) < W b
  · exact triplingAgreement_of_chargedInterval64Price hp hW hb hprice hbelow
  by_cases hreplayed : TriplingReplayedIntervalCovered b
  · exact triplingAgreement_of_replayedIntervalCovered hp hW hb9 hreplayed hbelow
  exact hs b hb hb9 hshallow hremaining hreplayed (Nat.le_of_not_gt hprice) hbelow

/-- For ranks with just a numerical price and a sufficiently large charge,
all comparisons at the charged price are supplied by the interval. -/
theorem collatz_of_jointReturnUnchargedComplementWith {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) (hge : ∀ b, shallowAdaptiveTriplingWeight b ≤ W b)
    (hrank : ∀ b, W b = b ∨ 256 * b ≤ W b)
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → ¬ TriplingReplayedIntervalCovered b →
      W b = b → TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1))) (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  apply collatz_of_jointReturnIntervalComplementWith hW hge ?_ n hn
  intro b hb hb9 hshallow hremaining hmixed hsmall hbelow
  obtain heq | hlarge := hrank b
  · exact hs b hb hb9 hshallow hremaining hmixed heq hbelow
  · omega

#print axioms triplingAgreement_of_ordinaryIntervalCovered
#print axioms triplingAgreement_of_kolpakovClockTwoCovered
#print axioms triplingAgreement_of_clockThirteenAffineCovered
#print axioms triplingAgreement_of_replayedIntervalCovered
#print axioms collatz_of_jointReturnIntervalComplementWith
#print axioms collatz_of_jointReturnUnchargedComplementWith

end CollatzConjecture
