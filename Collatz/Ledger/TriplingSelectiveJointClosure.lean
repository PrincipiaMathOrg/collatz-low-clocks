import Collatz.Ledger.TriplingSelectiveClockTwentyFourRank
import Collatz.Ledger.TriplingSelectiveShallowRank
import Collatz.Ledger.TriplingG2G4DepthZero
import Collatz.Ledger.TriplingPositiveTailLowGap
import Collatz.Ledger.TriplingPositiveTailFold
import Collatz.Ledger.TriplingPositiveTailAlternate
import Collatz.Ledger.TriplingPositiveTailZeroReturn
import Collatz.Ledger.TriplingPositiveTailEvenPhase
import Collatz.Ledger.TriplingCofactorWordCollision
import Collatz.Ledger.TriplingResonantPhaseThree

namespace CollatzConjecture

open Function

/-- A target whose price is lowered has already used five lower odd steps by clock eight.
The zero-excess two-odd return at its phase would require only four. -/
theorem triplingTwoOddCharged_avoidsSelectiveCylinder {W : ℕ → ℕ} {b : ℕ} (hb : 0 < b)
    (h : TriplingTwoOddChargedCoveredWith W b) : b % 512 ≠ 57 := by
  intro hcylinder
  obtain ⟨d, D, u, g, G, X, _, hphase, hbase, hg, hG, hZ, _, _, p, hE, hpG⟩ := h
  have h2mod : b % 2 = 1 := by rw [← Nat.mod_mod_of_dvd b (by decide : 2 ∣ 512), hcylinder]
  have hd : d = 0 := by
    by_contra! hne
    have hdiv : 2 ∣ b := by
      rw [hbase]
      exact (Nat.pow_dvd_pow 2 (by omega : 1 ≤ d)).trans (dvd_mul_right _ _)
    have := Nat.mod_eq_zero_of_dvd hdiv
    omega
  subst d
  simp only [pow_zero, one_mul] at hbase
  subst u
  obtain ⟨v, hv, hvOdd, _, _, _⟩ := triplingTwoOddShallow_prefix hb hg hG hZ
  have h4 : b % 4 = 1 := by rw [← Nat.mod_mod_of_dvd b (by decide : 4 ∣ 512), hcylinder]
  have h4v : (3 ^ D * b) % 4 = 1 := by
    have hdiv : (4 : ℕ) ∣ 2 ^ g * v := (Nat.pow_dvd_pow 2 hg).trans (dvd_mul_right _ _)
    rw [hv, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv]
  have hD : D = 2 := by
    rcases hphase with hD | hD
    · exact hD
    rw [hD, Nat.mul_mod, h4] at h4v
    contradiction
  subst D
  have h512v : (2 ^ g * v) % 512 = 0 := by
    have he : (9 * b) % 512 = 1 := by rw [Nat.mul_mod, hcylinder]
    rw [show 9 * b = 1 + 2 ^ g * v by exact hv, Nat.add_mod] at he
    have := Nat.mod_lt (2 ^ g * v) (by decide : 0 < 512)
    omega
  have hg9 : 9 ≤ g := by
    by_contra! hg'
    exact (adaptive_not_dvd_of_short hg' hvOdd) (Nat.dvd_of_mod_eq_zero h512v)
  have ht : 8 ≤ p.clock := by omega
  have hA : (triplingTwoOddShallowOffset g : ℤ) = (2 : ℤ) ^ g * (5 : ℕ) - 3 ^ 2 := by
    have hh : (4 : ℕ) ≤ 2 ^ g := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hg
    unfold triplingTwoOddShallowOffset
    rw [Int.ofNat_sub (by omega)]
    push_cast
    ring
  have hzInt : (3 : ℤ) ^ (2 + 2) * b + (2 : ℤ) ^ g * (5 : ℕ) - 3 ^ 2 =
      2 ^ p.clock * (2 * X) := by
    have hh : (3 : ℤ) ^ (2 + 2) * b + (triplingTwoOddShallowOffset g : ℤ) =
        2 ^ G * X := by exact_mod_cast hZ
    rw [hA, hpG, pow_succ] at hh
    linear_combination hh
  have hf (k : ℕ) : shortcutStep^[p.clock] (b + 2 ^ p.clock * k) = 1 + (2 * X + 81 * k) := by
    have hshape : (3 : ℤ) ^ (2 + 2) * (b + 2 ^ p.clock * k : ℕ) +
        ((2 : ℤ) ^ g * (5 : ℕ) - 3 ^ 2) = 2 ^ (p.clock + 0) * (2 * X + 81 * k : ℕ) := by
      push_cast
      simp only [Nat.add_zero]
      linear_combination hzInt
    simpa [hE] using triplingShiftedPositive_lift p hshape
  have hs0 : shortcutStep^[p.clock] b = 1 + 2 * X := by simpa using hf 0
  have hs1 := hf 1
  rw [shortcutIterate_add_pow, hs0] at hs1
  have hs : shortcutSlope p.clock b = 81 := by omega
  have hb256 : b % 256 = 57 := by rw [← Nat.mod_mod_of_dvd b (by decide : 256 ∣ 512), hcylinder]
  have hbForm : b = 57 + 2 ^ 8 * (b / 256) := by
    have hh := Nat.mod_add_div b 256
    omega
  have hs8 : shortcutSlope 8 b = 243 := by
    rw [hbForm, shortcutSlope_add_pow]
    decide
  let k := p.clock - 8
  rw [show p.clock = 8 + k by dsimp [k]; omega, shortcutSlope_add, hs8] at hs
  rw [shortcutSlope_eq_three_pow] at hs
  have hpow : 0 < (3 : ℕ) ^ shortcutOddCount k (shortcutStep^[8] b) := by positivity
  omega

/-- The selective discount preserves every existing two-odd charged return. -/
theorem triplingTwoOddChargedCoveredWith_selective {b : ℕ} (hb : 0 < b)
    (h : TriplingTwoOddChargedCoveredWith triplingMaximalRaisedWeight b) :
    TriplingTwoOddChargedCoveredWith triplingSelectiveRaisedWeight b := by
  have hcylinder := triplingTwoOddCharged_avoidsSelectiveCylinder hb h
  have heq : triplingSelectiveRaisedWeight b = triplingMaximalRaisedWeight b := by
    simp [triplingSelectiveRaisedWeight, hcylinder]
  obtain ⟨d, D, u, g, G, X, t, hphase, hbase, hg, hG, hZ, hX, hprice, hp⟩ := h
  exact ⟨d, D, u, g, G, X, t, hphase, hbase, hg, hG, hZ, hX, heq.symm ▸ hprice, hp⟩

/-- An exact match at either short prefix uses just one weighted comparison. -/
def TriplingShortMatchedPrefixCovered (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ d D u g v h m z w H X : ℕ, h ≤ 2 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧ 2 ≤ g ∧
    3 ^ D * u = 1 + 2 ^ g * v ∧ shortcutStep^[h] v = w ∧
    2 ^ h * w = 3 ^ m * v + z ∧ w = 2 ^ H * X ∧
    ∃ p : TriplingShiftedPositiveLanding (D + m) ((2 : ℤ) ^ g * z - 3 ^ m),
      p.clock ≤ g + h + H ∧
      let j := 3 + (g + h + H - p.clock) + 2 * p.excess
      (2 ^ j * X) % 81 = 8 ∧ W ((1 + 2 ^ j * X) / 9) < W b

theorem triplingAgreement_of_shortMatchedPrefixCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (h : TriplingShortMatchedPrefixCovered W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, g, v, h, m, z, w, H, X, _, hphase, hbase, hg, hu, hrun, ha, hw, p, hclock, hmod, hprice⟩ := h
  exact triplingAgreement_of_upperPrefixMatchedPositiveLanding hp p hphase hbase hg hu hrun ha hw
    (K := g + h + H - p.clock) (by omega) rfl hmod hprice hbelow

/-- The normalized even-quarter branch can use the exact price of the selected rank. -/
def TriplingG10EvenQuarterCoveredWith (W : ℕ → ℕ) (b : ℕ) : Prop :=
  b % 18432 = 5221 ∧ ∃ j v w c, 1 ≤ j ∧ Odd v ∧
    9 * b + 115 = 1024 * (2 ^ j * v) ∧ 3 ^ (j + 2) * v = 4 * w + 1 ∧
    w % 8 = 2 ∧ 3 * w + 2 = 8 * c ∧ W c < W b

theorem triplingAgreement_of_G10EvenQuarterCoveredWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (h : TriplingG10EvenQuarterCoveredWith W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hb, j, v, w, c, hj, hv, hS, hz, hw, hc, hpay⟩ := h
  exact triplingAgreement_of_G10PaidEvenQuarter hp hb hj hv hS hz hw hc hpay hbelow

private theorem triplingSelectiveRaisedWeight_clockTen {b : ℕ} (hb : b % 18432 = 5221) :
    triplingSelectiveRaisedWeight b = 1048576 * b := by
  have h512 : b % 512 = 101 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 512 ∣ 18432), hb]
  have h4 : b % 4 = 1 := by rw [← Nat.mod_mod_of_dvd b (by decide : 4 ∣ 512), h512]
  have hshift : (3 * b + 1) % 512 = 304 := by
    rw [Nat.add_mod, Nat.mul_mod, h512]
  simp [triplingSelectiveRaisedWeight, h512, triplingMaximalRaisedWeight, h4, hshift]

/-- All even-quarter runs up to twelve pay under the selective rank, including charged helpers. -/
theorem triplingG10EvenQuarterCoveredWith_selective {b j v w c : ℕ}
    (hb : b % 18432 = 5221) (hj : 1 ≤ j) (hmax : j ≤ 12) (hv : Odd v)
    (hS : 9 * b + 115 = 1024 * (2 ^ j * v)) (hz : 3 ^ (j + 2) * v = 4 * w + 1)
    (hw : w % 8 = 2) (hc : 3 * w + 2 = 8 * c) :
    TriplingG10EvenQuarterCoveredWith triplingSelectiveRaisedWeight b := by
  have hcb := triplingG10_evenQuarterPrice hv.pos hS hz hc (triplingG10_evenQuarterRate hj hmax)
  refine ⟨hb, j, v, w, c, hj, hv, hS, hz, hw, hc, ?_⟩
  rw [triplingSelectiveRaisedWeight_clockTen hb]
  exact (triplingSelectiveRaisedWeight_compatible.2.1 c).trans_lt (by omega)

/-- The joint split admits a compatible rank once the few rank-specific
returns and the two shallow budget conditions are supplied. -/
theorem collatz_of_compatibleSelectiveJointReturnComplement {W : ℕ → ℕ}
    (hW : TriplingRaisedWeightCompatible W) (hDeep : ∀ b, deepAdaptiveTriplingWeight b ≤ W b)
    (hReserved : ∀ b, b % 16 = 9 → TriplingShallowPriceReserved b → 1048576 * b ≤ W b)
    (closeBand : ∀ {b : ℕ}, (∀ x, ReachesOne x ↔ ReachesOne (shortcutStep x)) →
      b % 262144 = 203877 → TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (transferCharged : ∀ {b : ℕ}, 0 < b → TriplingTwoOddChargedCoveredWith triplingMaximalRaisedWeight b →
      TriplingTwoOddChargedCoveredWith W b)
    (closeNine : ∀ {b : ℕ}, (∀ x, ReachesOne x ↔ ReachesOne (shortcutStep x)) →
      TriplingSelectiveSecondaryNineCovered b → TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (closeThree : ∀ {b : ℕ}, (∀ x, ReachesOne x ↔ ReachesOne (shortcutStep x)) → b % 9 = 1 →
      TriplingSelectiveSecondaryThreeCovered b → TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (closeDepthZero : ∀ {b : ℕ}, (∀ x, ReachesOne x ↔ ReachesOne (shortcutStep x)) → b % 9 = 1 →
      TriplingG2G4DepthZeroCovered b → TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (fullClockTen : ∀ {b : ℕ}, b % 18432 = 5221 → W b = 1048576 * b)
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → b % 262144 ≠ 203877 →
      ¬ TriplingTwoOddChargedCoveredWith triplingMaximalRaisedWeight b →
      ¬ TriplingSelectiveSecondaryNineCovered b →
      ¬ TriplingSelectiveSecondaryThreeCovered b →
      ¬ TriplingShortMatchedPrefixCovered W b →
      ¬ TriplingG2G4DepthZeroCovered b →
      ¬ TriplingDepthZeroPredecessorCoveredWith W b →
      ¬ TriplingLowSecondaryWidthOneRankCovered W b →
      ¬ TriplingG10EvenQuarterCoveredWith W b →
      ¬ TriplingG10FoldEvenQuarterCovered b →
      ¬ TriplingG10AlternateLowGapCovered b → ¬ TriplingG10ZeroReturnCovered b →
      ¬ TriplingG10EvenPositiveCoveredWith W b →
      ¬ TriplingCofactorWordCoveredWith W 128 b →
      ¬ TriplingResonantPhaseThreeCoveredWith W b →
      TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_shallowTriplingComplementWithPriceGuards hW hDeep hReserved ?_ n hn
  intro b hb hb9 hcovered hbelow
  apply triplingAgreement_of_jointReturnSplit hp hW hb hb9 hcovered hbelow
  intro hremaining
  by_cases hband : b % 262144 = 203877
  · exact closeBand hp hband hbelow
  by_cases hcharged : TriplingTwoOddChargedCoveredWith triplingMaximalRaisedWeight b
  · exact triplingAgreement_of_twoOddChargedCoveredWith hp hW hb
      (transferCharged hb hcharged) hbelow
  by_cases hnine : TriplingSelectiveSecondaryNineCovered b
  · exact closeNine hp hnine hbelow
  by_cases hthree : TriplingSelectiveSecondaryThreeCovered b
  · exact closeThree hp hb9 hthree hbelow
  by_cases hmatched : TriplingShortMatchedPrefixCovered W b
  · exact triplingAgreement_of_shortMatchedPrefixCovered hp hmatched hbelow
  by_cases hdepthZero : TriplingG2G4DepthZeroCovered b
  · exact closeDepthZero hp hb9 hdepthZero hbelow
  by_cases hpredecessor : TriplingDepthZeroPredecessorCoveredWith W b
  · exact triplingAgreement_of_depthZeroPredecessorCoveredWith hp hW hpredecessor hbelow
  by_cases hwidthOne : TriplingLowSecondaryWidthOneRankCovered W b
  · exact triplingAgreement_of_lowSecondaryWidthOneRankCovered hp hW hwidthOne hbelow
  by_cases hquarter : TriplingG10EvenQuarterCoveredWith W b
  · exact triplingAgreement_of_G10EvenQuarterCoveredWith hp hquarter hbelow
  by_cases hfold : TriplingG10FoldEvenQuarterCovered b
  · exact triplingAgreement_of_G10FoldEvenQuarterCovered hp hW
      (fullClockTen hfold.1) hfold hbelow
  by_cases halt : TriplingG10AlternateLowGapCovered b
  · exact triplingAgreement_of_G10AlternateLowGapCovered hp hW
      (fullClockTen halt.1) halt hbelow
  by_cases hzero : TriplingG10ZeroReturnCovered b
  · exact triplingAgreement_of_G10ZeroReturnCovered hp hW
      (fullClockTen hzero.1) hzero hbelow
  by_cases heven : TriplingG10EvenPositiveCoveredWith W b
  · exact triplingAgreement_of_G10EvenPositiveCoveredWith hp hW heven hbelow
  by_cases hwords : TriplingCofactorWordCoveredWith W 128 b
  · exact triplingAgreement_of_cofactorWordCoveredWith hp hb9 hwords hbelow
  by_cases hphaseThree : TriplingResonantPhaseThreeCoveredWith W b
  · exact triplingAgreement_of_resonantPhaseThreeCoveredWith hp hW hphaseThree hbelow
  exact hs b hb hb9 hcovered hremaining hband hcharged hnine hthree hmatched hdepthZero hpredecessor hwidthOne hquarter hfold halt hzero heven
    hwords hphaseThree hbelow

theorem triplingSelectiveRaisedWeight_clockTwoPredecessor (j : ℕ) :
    triplingSelectiveRaisedWeight (397 + 576 * j) = 1048576 * (397 + 576 * j) := by
  have h8 : (397 + 576 * j) % 8 = 5 := by omega
  have hmod := (Nat.mod_mod_of_dvd (397 + 576 * j) (by decide : 8 ∣ 512)).trans h8
  have hn : (397 + 576 * j) % 512 ≠ 57 := by omega
  simp [triplingSelectiveRaisedWeight, hn, triplingMaximalRaisedWeight_clockTwoPredecessor]

theorem triplingSelectiveClockTwentyFourWeight_clockTwoPredecessor (j : ℕ) :
    triplingSelectiveClockTwentyFourWeight (397 + 576 * j) = 1048576 * (397 + 576 * j) :=
  triplingSelectiveClockTwentyFourWeight_full_of_full (triplingSelectiveRaisedWeight_clockTwoPredecessor j).ge

theorem triplingSelectiveRaisedWeight_clockFourPredecessor (k : ℕ) :
    triplingSelectiveRaisedWeight (73 + 288 * k) = 1048576 * (73 + 288 * k) := by
  have h32 : (73 + 288 * k) % 32 = 9 := by omega
  have hmod := (Nat.mod_mod_of_dvd (73 + 288 * k) (by decide : 32 ∣ 512)).trans h32
  have hn : (73 + 288 * k) % 512 ≠ 57 := by omega
  simp [triplingSelectiveRaisedWeight, hn, triplingMaximalRaisedWeight_clockFourPredecessor]

theorem triplingSelectiveClockTwentyFourWeight_clockFourPredecessor (k : ℕ) :
    triplingSelectiveClockTwentyFourWeight (73 + 288 * k) = 1048576 * (73 + 288 * k) :=
  triplingSelectiveClockTwentyFourWeight_full_of_full (triplingSelectiveRaisedWeight_clockFourPredecessor k).ge

/-- The selective rank retains the earlier exits and permits the phase-matched secondary return. -/
theorem collatz_of_selectiveJointReturnComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → b % 262144 ≠ 203877 →
      ¬ TriplingTwoOddChargedCoveredWith triplingMaximalRaisedWeight b →
      ¬ TriplingSelectiveSecondaryNineCovered b →
      ¬ TriplingSelectiveSecondaryThreeCovered b →
      ¬ TriplingShortMatchedPrefixCovered triplingSelectiveRaisedWeight b →
      ¬ TriplingG2G4DepthZeroCovered b →
      ¬ TriplingDepthZeroPredecessorCoveredWith triplingSelectiveRaisedWeight b →
      ¬ TriplingLowSecondaryWidthOneRankCovered triplingSelectiveRaisedWeight b →
      ¬ TriplingG10EvenQuarterCoveredWith triplingSelectiveRaisedWeight b →
      ¬ TriplingG10FoldEvenQuarterCovered b →
      ¬ TriplingG10AlternateLowGapCovered b → ¬ TriplingG10ZeroReturnCovered b →
      ¬ TriplingG10EvenPositiveCoveredWith triplingSelectiveRaisedWeight b →
      ¬ TriplingCofactorWordCoveredWith triplingSelectiveRaisedWeight 128 b →
      ¬ TriplingResonantPhaseThreeCoveredWith triplingSelectiveRaisedWeight b →
      TriplingAgreementBelowWith triplingSelectiveRaisedWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n :=
  collatz_of_compatibleSelectiveJointReturnComplement triplingSelectiveRaisedWeight_compatible
    deepAdaptiveTriplingWeight_le_selective (fun _ hb hr => (triplingSelectiveRaisedWeight_of_reserved hb hr).ge)
    (fun hp h hbelow => triplingAgreement_of_chargedMinusOneBandSelective hp h hbelow)
    (fun hb h => triplingTwoOddChargedCoveredWith_selective hb h)
    (fun hp h hbelow => triplingAgreement_of_selectiveSecondaryNineCovered hp h hbelow)
    (fun hp hb9 h hbelow => triplingAgreement_of_selectiveSecondaryThreeCovered hp hb9 h hbelow)
    (fun {b} hp hb9 h hbelow => triplingAgreement_of_g2G4DepthZeroCovered hp (b := b) hb9 h hbelow)
    triplingSelectiveRaisedWeight_clockTen hs n hn

/-- The narrow clock-24 charge closes the remaining phase-two profile.
The weighted guards are evaluated at the extended rank. -/
theorem collatz_of_selectiveClockTwentyFourJointReturnComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → (9 * b - 1) % 33554432 ≠ 16777216 →
      b % 262144 ≠ 203877 →
      ¬ TriplingTwoOddChargedCoveredWith triplingMaximalRaisedWeight b →
      ¬ TriplingSelectiveSecondaryNineCovered b →
      ¬ TriplingSelectiveSecondaryThreeCovered b →
      ¬ TriplingShortMatchedPrefixCovered triplingSelectiveClockTwentyFourWeight b →
      ¬ TriplingG2G4DepthZeroCovered b →
      ¬ TriplingDepthZeroPredecessorCoveredWith triplingSelectiveClockTwentyFourWeight b →
      ¬ TriplingLowSecondaryWidthOneRankCovered triplingSelectiveClockTwentyFourWeight b →
      ¬ TriplingG10EvenQuarterCoveredWith triplingSelectiveClockTwentyFourWeight b →
      ¬ TriplingG10FoldEvenQuarterCovered b →
      ¬ TriplingG10AlternateLowGapCovered b → ¬ TriplingG10ZeroReturnCovered b →
      ¬ TriplingG10EvenPositiveCoveredWith triplingSelectiveClockTwentyFourWeight b →
      ¬ TriplingCofactorWordCoveredWith triplingSelectiveClockTwentyFourWeight 128 b →
      ¬ TriplingResonantPhaseThreeCoveredWith triplingSelectiveClockTwentyFourWeight b →
      TriplingAgreementBelowWith triplingSelectiveClockTwentyFourWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have htransfer {b : ℕ} (hb : 0 < b) (h : TriplingTwoOddChargedCoveredWith triplingMaximalRaisedWeight b) :
      TriplingTwoOddChargedCoveredWith triplingSelectiveClockTwentyFourWeight b := by
    obtain ⟨d, D, u, g, G, X, t, hp, hbase, hg, hG, hZ, hX, hprice, hfinish⟩ :=
      triplingTwoOddChargedCoveredWith_selective hb h
    exact ⟨d, D, u, g, G, X, t, hp, hbase, hg, hG, hZ, hX,
      hprice.trans_le (triplingSelectiveRaisedWeight_le_clockTwentyFour b), hfinish⟩
  apply collatz_of_compatibleSelectiveJointReturnComplement triplingSelectiveClockTwentyFourWeight_compatible
    deepAdaptiveTriplingWeight_le_clockTwentyFour
    (fun _ hb hr =>
      ((triplingSelectiveRaisedWeight_of_reserved hb hr).ge.trans
        (triplingSelectiveRaisedWeight_le_clockTwentyFour _)))
    (fun hp h hbelow => triplingAgreement_of_chargedMinusOneBandClockTwentyFour hp h hbelow) htransfer
    (fun hp h hbelow => triplingAgreement_of_selectiveClockTwentyFourNineCovered hp h hbelow)
    (fun hp hb9 h hbelow => triplingAgreement_of_selectiveClockTwentyFourThreeCovered hp hb9 h hbelow)
    (fun {b} hp hb9 h hbelow => triplingAgreement_of_g2G4DepthZeroClockTwentyFourCovered hp (b := b) hb9 h hbelow)
    triplingSelectiveClockTwentyFourWeight_clockTen ?_ n hn
  intro b hb hb9 hcovered hremaining hband hcharged hnine hthree hmatched hdepthZero hpredecessor hwidthOne hquarter hfold halt hzero heven
    hwords hphaseThree hbelow
  by_cases hclock : (9 * b - 1) % 33554432 = 16777216
  · let j := (9 * b - 1) / 33554432
    have hdiv := Nat.mod_add_div (9 * b - 1) 33554432
    rw [hclock] at hdiv
    change 16777216 + 33554432 * j = 9 * b - 1 at hdiv
    have hshape : (3 : ℕ) ^ 2 * b = 1 + 2 ^ 24 * (1 + 2 * j) := by norm_num; omega
    have hv : Odd (1 + 2 * j) := ⟨j, by omega⟩
    have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
      rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
      exact (shortcutReachesOne_step_iff x).symm
    exact triplingAgreement_of_selectiveClockTwentyFourPhaseTwo hp hshape hv hb9 hbelow
  exact hs b hb hb9 hcovered hremaining hclock hband hcharged hnine hthree hmatched hdepthZero hpredecessor hwidthOne hquarter hfold
    halt hzero heven hwords hphaseThree hbelow

#print axioms triplingTwoOddCharged_avoidsSelectiveCylinder
#print axioms triplingTwoOddChargedCoveredWith_selective
#print axioms triplingAgreement_of_shortMatchedPrefixCovered
#print axioms triplingAgreement_of_G10EvenQuarterCoveredWith
#print axioms triplingSelectiveRaisedWeight_clockTwoPredecessor
#print axioms triplingSelectiveClockTwentyFourWeight_clockTwoPredecessor
#print axioms triplingSelectiveRaisedWeight_clockFourPredecessor
#print axioms triplingSelectiveClockTwentyFourWeight_clockFourPredecessor
#print axioms triplingG10EvenQuarterCoveredWith_selective
#print axioms collatz_of_compatibleSelectiveJointReturnComplement
#print axioms collatz_of_selectiveJointReturnComplement
#print axioms collatz_of_selectiveClockTwentyFourJointReturnComplement

end CollatzConjecture
