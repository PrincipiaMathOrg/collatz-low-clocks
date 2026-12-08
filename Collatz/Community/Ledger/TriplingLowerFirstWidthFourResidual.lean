import Collatz.Community.Ledger.TriplingLowerFirstWidthFour
import Collatz.Ledger.TriplingJointReturnClosure

namespace CollatzConjecture.E4HardRemaining
set_option maxHeartbeats 2000000
private abbrev row (k : ℕ) := 4475594604687641966611 + 10770288703062316941312 * k
private theorem depth0 {k d u : ℕ} (eq : row k = 2^d*u) : d=0 := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [pow_succ, Nat.mul_right_comm] at eq
    unfold row at eq
    omega
private theorem split0 {k d u : ℕ} (eq : row k = 2^d*u) : d=0 ∧ u=row k := by
  have h:=depth0 eq
  subst d
  simp_all
private theorem dv {a n : ℕ} (h : a≤n) (x : ℕ) : 2^a ∣ 2^n*x :=
  (Nat.pow_dvd_pow 2 h).trans (dvd_mul_right _ _)
private theorem clock {k D g w : ℕ} (ph : D=2 ∨ D=3) (hg : 2≤g) (hw : Odd w)
    (eq : 3^D*row k=1+2^g*w) : D=3 ∧ g=9 := by
  obtain ⟨x,hx⟩:=dv hg w
  obtain ⟨z,hz⟩:=hw
  rcases ph with rfl|rfl
  · norm_num [row] at eq; omega
  refine ⟨rfl,?_⟩
  by_cases hi : 10≤g
  · obtain ⟨t,ht⟩:=dv hi w
    norm_num [row] at eq; omega
  have bound : g≤9 := by omega
  interval_cases g <;> norm_num [row] at eq <;> omega
end CollatzConjecture.E4HardRemaining

namespace CollatzConjecture.E4HardRemaining
set_option maxHeartbeats 3000000
private theorem free (k : ℕ) : ¬ TriplingFreePhaseBase (row k) := by
  rintro ⟨g,u,eq,_⟩
  unfold row at eq
  omega
private theorem light (k : ℕ) : shallowAdaptiveTriplingWeight (row k) = row k := by
  rw [shallowAdaptiveTriplingWeight,deepAdaptiveTriplingWeight,adaptiveTriplingWeight]
  simp only [free, false_or]
  unfold extendedTriplingWeight row
  split_ifs <;> omega
private theorem shallow (k : ℕ) : ¬ TriplingShallowAdaptiveCovered (row k) := by
  unfold TriplingShallowAdaptiveCovered
  simp only [free, false_or]
  intro h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  · unfold ExtendedTriplingCovered JointTriplingCharged TriplingDeep TriplingBudgetProgression row at h
    omega
  · unfold row at h; omega
  · unfold TriplingAdditionalMinusTwentySixCovered row at h; omega
  · unfold TriplingMinusTwentySixTerminalCovered row at h; omega
  · obtain ⟨⟨d,u,eq,_,hph⟩,_⟩:=h
    obtain ⟨rfl,rfl⟩:=split0 eq
    norm_num [row] at hph
    omega
  · obtain ⟨l,q,n,v,t,e,r,eq,_⟩:=h
    unfold row at eq; omega
  · unfold row at h; omega
  · unfold row at h; omega
  · obtain ⟨l,n,v,eq,_⟩:=h
    unfold row at eq; omega
  · obtain ⟨l,n,v,eq,_⟩:=h
    unfold row at eq; omega
  · unfold row at h; omega
end CollatzConjecture.E4HardRemaining

namespace CollatzConjecture.E4HardRemaining
set_option maxHeartbeats 2000000

private theorem guard35 (k : ℕ) : ¬ TriplingLowerPositiveCofactor151Covered (row k) := by
  rintro ⟨d, D, δ, u, t, x0, x1, x2, x3, hb, hu, _⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  interval_cases δ <;> norm_num [row] at hu <;> omega

private theorem guard36 (k : ℕ) : ¬ TriplingLowerPositiveEarlierCofactorCovered (row k) := by
  rintro ⟨d, D, δ, u, s, t, x0, x1, x2, x3, hb, hu, _, _, hs⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  have h5 : 5 ≤ s := by omega
  obtain ⟨z,hz⟩:=dv h5 t
  interval_cases δ <;> norm_num [row] at hu <;> omega

private theorem guard37 (k : ℕ) : ¬ TriplingLowerPositiveCofactor148MixedTerminalCovered (row k) := by
  rintro ⟨d, D, δ, u, t, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard38 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149Covered (row k) := by
  rintro ⟨d, D, δ, u, t, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard39 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149LongPhaseOneCovered (row k) := by
  rintro ⟨d, D, δ, u, t, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard40 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149FreeAtSevenCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, z, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard41 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149SecondaryCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, s, q, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard42 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOnePositiveCovered (row k) := by
  rintro ⟨d, D, δ, u, t, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard43 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneEvenGapFreeCovered (row k) := by
  rintro ⟨d, D, δ, u, t, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard44 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneHalfCovered (row k) := by
  rintro ⟨d, D, δ, u, t, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard45 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149FreeNeighborCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, r, q, j, z, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard46 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149HighRationalCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard47 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149PairedRationalCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard48 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149ProtectedTwoCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, E, n, v, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard49 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149ChargedHalfCovered (row k) := by
  rintro ⟨_, d, D, δ, u, t, h, w, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard50 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149SmallRationalCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, c, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard51 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149ProtectedSecondaryCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, r, q, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard52 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149SecondaryNearOneCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, s, v, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard53 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149LocalConvergenceCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, r, q, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard54 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneQuarterCovered (row k) := by
  rintro ⟨d, D, δ, u, t, w, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard55 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneCompanionCovered (row k) := by
  rintro ⟨d, D, δ, u, t, k, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard56 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneRankCovered (row k) := by
  rintro ⟨d, D, δ, u, t, w, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard57 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneSmallReturnCovered (row k) := by
  rintro ⟨d, D, δ, u, t, k, z, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard58 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOnePrecisionCovered (row k) := by
  rintro ⟨d, D, δ, u, t, a, H, z, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard59 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneEvenLiftCovered (row k) := by
  rintro ⟨d, D, δ, u, t, w, H, z, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard60 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour148QuarterCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard61 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneAdjacentDescentCovered (row k) := by
  rintro ⟨d, D, δ, u, t, k, j, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard62 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneTerminalCovered (row k) := by
  rintro ⟨d, D, δ, u, t, k, j, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard63 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneGapTerminalCovered (row k) := by
  rintro ⟨d, D, δ, u, t, k, j, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard64 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149ShortSecondaryCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, E, n, v, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard65 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149ShortSecondaryFreeCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, E, x, k, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard66 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149PaidLandingCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, E, x, kL, kR, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard67 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149ShortSecondaryFourFreeCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, y, z, k, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard68 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149ShiftedFreeCovered (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, r, q, k, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard69 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149SingleHalvingCovered extendedTriplingWeight (row k) := by
  rintro ⟨d, D, δ, u, t, h, w, r, q, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard70 (k : ℕ) : ¬ TriplingLowerPowerTwoTerminalCovered (row k) := by
  rintro ⟨B, d, D, δ, u, t, x0, x1, x2, x3, hb, _⟩
  have := depth0 hb
  omega

private theorem guard71 (k : ℕ) : ¬ TriplingClockTwentyNineAffineCovered (row k) := by
  rintro ⟨_, d, D, u, v, h, t, hb, hd, _⟩
  have := depth0 hb
  omega

private theorem guard72 (k : ℕ) : ¬ TriplingClockTwentyNineZeroAttachmentCovered (row k) := by
  rintro ⟨_, d, D, u, v, hb, hd, _⟩
  have := depth0 hb
  omega

private theorem guard73 (k : ℕ) : ¬ TriplingClockTwentyNinePositiveTailCovered (row k) := by
  rintro ⟨_, d, D, u, v, h, t, hb, hd, _⟩
  have := depth0 hb
  omega

private theorem guard74 (k : ℕ) : ¬ TriplingClockTwentyNineIntermediatePositiveCovered (row k) := by
  rintro ⟨_, d, D, u, v, h, t, hb, hd, _⟩
  have := depth0 hb
  omega

private theorem guard75 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneMinusEightCovered (row k) := by
  rintro ⟨d, D, δ, u, t, w, x, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

private theorem guard76 (k : ℕ) : ¬ TriplingLowerPhaseThirtyFour149DepthOneOutsideCharge (row k) := by
  rintro ⟨d, D, δ, u, t, w, x, x0, x1, x2, hb, _⟩
  have := depth0 hb
  omega

end CollatzConjecture.E4HardRemaining

namespace CollatzConjecture.E4HardRemaining
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
private theorem guard0 (k : ℕ) : ¬ TriplingAdjacentMixedCovered (row k) := by
  rintro ⟨d,u,hd,_,hb,_⟩; have := depth0 hb; omega

private theorem guard1 (k : ℕ) : ¬ TriplingSecondaryUpperReturnCovered (row k) := by
  rintro ⟨d,D,u,v,H,X,_,hD,hb,hv,_,eq,_⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  rcases hD with rfl|rfl <;> have hg := clock (by omega) (by decide) hv eq <;> rcases hg with ⟨h1,h2⟩ <;> norm_num [triplingSecondaryUpperFirstDepth] at *

private theorem guard2 (k : ℕ) : ¬ TriplingShortEqualSignedCovered (row k) := by
  rintro ⟨_,d,h,p,u,hd,_,_,_,hb⟩; have := depth0 hb; omega

private theorem guard3 (k : ℕ) : ¬ TriplingTwoOddUpperPrefixCovered (row k) := by
  rintro ⟨G,X,hG,_,h|h⟩ <;> obtain ⟨z,hz⟩:=dv (show 10 ≤ G by omega) X <;> unfold row at h <;> omega

private theorem guard4 (k : ℕ) : ¬ TriplingUpperPrefixFreeCovered (row k) := by
  rintro (h|h|⟨d,D,u,g,v,_,hD,hb,hg,hv,e,cl⟩)
  · unfold row at h; omega
  · unfold row at h; omega
  · obtain ⟨rfl,rfl⟩:=split0 hb
    obtain ⟨rfl,rfl⟩:=clock hD hg hv e
    exact (by decide : ¬ ((triplingUpperHalvingExcess 3 = 0 ∧ 9 = triplingUpperHalvingClock 3 + 2) ∨
      (triplingUpperHalvingExcess 3 = 1 ∧ 9 = triplingUpperHalvingClock 3))) cl

private theorem guard5 (k : ℕ) : ¬ TriplingTwoOddShallowPrefixCovered (row k) := by
  rintro ⟨d,D,u,g,G,X,_,ph,hb,hg,hG,_,e⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  obtain ⟨z,hz⟩:=dv (show 9 ≤ G by omega) X
  rcases ph with rfl|rfl <;> rcases hg with rfl|rfl <;> norm_num [triplingTwoOddShallowOffset,triplingSecondaryUpperFirstDepth,row] at e <;> omega

private theorem guard6 (k : ℕ) : ¬ TriplingTwoOddShallowFreeCovered (row k) := by
  rintro ⟨d,D,u,g,v,G,X,_,ph,hb,e,cl,hX,ex⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  have bound : g ≤ 9 := by
    by_contra! far
    obtain ⟨z,hz⟩:=dv (show 10 ≤ g by omega) v
    rcases ph with rfl|rfl <;> norm_num [row] at e <;> omega
  obtain ⟨z,hz⟩:=hX
  rcases ph with rfl|rfl <;> interval_cases g <;> first
    | change none = some G at cl; contradiction
    | change some 11 = some G at cl; cases cl; norm_num [triplingTwoOddShallowOffset,row] at ex; omega
    | change some 12 = some G at cl; cases cl; norm_num [triplingTwoOddShallowOffset,row] at ex; omega
    | change some 7 = some G at cl; cases cl; norm_num [triplingTwoOddShallowOffset,row] at ex; omega


private theorem guard7 (k : ℕ) : ¬ TriplingIntegerAnchorTwoOddCovered (row k) := by
  rintro ⟨d,u,hd,hb,_⟩; have := depth0 hb; omega

private theorem guard9 (k : ℕ) : ¬ TriplingTwoOddG4RationalCovered (row k) := by
  rintro ⟨d,D,u,G,X,T,ph,hb,_,_,eq,_⟩; obtain ⟨rfl,rfl⟩:=split0 hb; rcases ph with rfl|rfl <;> have bad : (none : Option ℕ)=some T := eq <;> contradiction

private theorem guard10 (k : ℕ) : ¬ TriplingG10RationalPhaseCovered (row k) := by
  rintro ⟨_,_,_,_,h|h|h⟩ <;> obtain ⟨hr,_⟩:=h <;> unfold row at hr <;> omega

private theorem guard11 (k : ℕ) : ¬ TriplingG2G4NegativeCovered (row k) := by
  rintro ⟨d,u,p,hp,hb,_,_,ph,_⟩
  have table : ∀ p ∈ triplingG2G4NegativeProfiles, 6 ≤ p.depth := by decide
  have := table p hp; have := depth0 hb; omega

private theorem guard12 (k : ℕ) : ¬ TriplingG2G4MixedCovered (row k) := by
  rintro ⟨d,u,p,hp,hb,_,hm,_⟩
  have table : ∀ p ∈ triplingG2G4MixedProfiles, 3 ≤ p.minDepth := by decide
  have := table p hp; have := depth0 hb; omega

private theorem guard13 (k : ℕ) : ¬ TriplingG2G4OddRunCovered (row k) := by
  rintro ⟨d,u,S,j,t,hb,hr,_⟩; obtain ⟨rfl,rfl⟩:=split0 hb; unfold row at hr; omega

private theorem guard14 (k : ℕ) : ¬ TriplingG2G4PositiveCovered (row k) := by
  rintro ⟨d,u,p,hp,s,w,hb,_,_,ph,hr,_⟩
  have table : ∀ p ∈ triplingG2G4PositiveProfiles, (p.depth=2 ∨ p.depth=3) → p.seed≠19 := by decide
  obtain ⟨rfl,rfl⟩:=split0 hb
  have := table p hp ph
  unfold row at hr; omega

private theorem guard15 (k : ℕ) : ¬ TriplingG2G4OddRunBandsCovered (row k) := by
  rintro ⟨r,hr,d,u,j,t,hb,hd,_⟩
  have table : ∀ r ∈ triplingG2G4OddRunRows, 0 ∉ r.depths := by decide
  exact table r hr (depth0 hb ▸ hd)

private theorem guard16 (k : ℕ) : ¬ TriplingG2G4ScaledPositiveCovered (row k) := by
  rintro ⟨d,D,u,S,s,w,hb,_,_,ph,hS,hS',hr,_⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  have low : ∀ i : Fin 4, ∀ j : Fin 4, (i.val=2 ∨ i.val=3) → 1 ≤ j.val →
      (triplingG2G4ScaledPositiveProfile i j).seed≠19 := by decide
  have := low ⟨D,by omega⟩ ⟨S,by omega⟩ ph hS
  change (triplingG2G4ScaledPositiveProfile D S).seed≠19 at this
  have eq : row k%32=19 := by unfold row; omega
  omega

private theorem guard17 (k : ℕ) : ¬ TriplingTwoOddG5PositiveCovered (row k) := by
  rintro ⟨d,D,u,g,p,_,ph,hg,hb,htab,hr⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  have hh : ((triplingTwoOddG5PositiveRow D g).map (fun p => decide (7 ≤ p.precision)))=some true := by
    rcases ph with rfl|rfl <;> rcases hg with rfl|rfl <;> decide
  rw [htab] at hh
  have h7 : 7 ≤ p.precision := of_decide_eq_true (Option.some.inj hh)
  have hdv : 128 ∣ 2 ^ p.precision := Nat.pow_dvd_pow 2 h7
  have small := congrArg (fun x : ℕ => x%128) hr
  change row k % 2^p.precision % 128 = triplingTwoOddPositiveReference D g 5 % 128 at small
  rw [Nat.mod_mod_of_dvd _ hdv] at small
  have eq : row k%128=19 := by unfold row; omega
  rw [eq] at small
  rcases ph with rfl|rfl <;> rcases hg with rfl|rfl <;> revert small <;> decide
end CollatzConjecture.E4HardRemaining

namespace CollatzConjecture.E4HardRemaining
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
private theorem guard18 (k : ℕ) : ¬ TriplingResonantDepthZeroCovered (row k) := by
  rintro ⟨h,_⟩; unfold row at h; omega

private theorem guard19 (k : ℕ) : ¬ TriplingAboveReferenceGeneralCovered (row k) := by
  rintro ⟨p,hp,d,n,q,hd,_,_,hb⟩
  have table : ∀ p ∈ triplingAboveReferenceGeneralProfiles, 1 ≤ p.minDepth := by decide
  have := table p hp; have := depth0 hb; omega

private theorem guard20 (k : ℕ) : ¬ TriplingResonantInverseCovered (row k) := by
  rintro ⟨p,hp,k',hb,_⟩
  have table : ∀ p ∈ triplingResonantInverseProfiles, 1 ≤ p.depth := by decide
  have := table p hp; have := depth0 hb; omega

private theorem guard21 (k : ℕ) : ¬ TriplingTwoOddAlternateCovered (row k) := by
  rintro ⟨d,D,u,g,G,X,hb,_,_,_,_,_,h⟩; have := depth0 hb
  rcases h with ⟨_,h,_⟩|⟨_,h,_⟩|⟨_,h⟩|⟨_,h⟩ <;> omega

private theorem guard22 (k : ℕ) : ¬ TriplingResonantShortPhaseCovered (row k) := by
  rintro ⟨d,j,g,v,_,hb,_⟩; have h:=depth0 hb; subst d; norm_num [row] at hb; omega

private theorem guard23 (k : ℕ) : ¬ TriplingResonantPhaseThreeDeepSwapCovered (row k) := by
  rintro ⟨j,hj,h|h⟩ <;> norm_num [row] at h <;> omega

private theorem guard24 (k : ℕ) : ¬ TriplingResonantDepthOneRationalCovered (row k) := by
  rintro ⟨j,g,u,hb,_⟩; unfold row at hb; omega

private theorem guard25 (k : ℕ) : ¬ TriplingDepthThreePositiveCovered (row k) := by
  rintro (⟨d,u,H,t,_,hb,hH,_,eq⟩|⟨m,hm,eq⟩)
  · obtain ⟨rfl,rfl⟩:=split0 hb
    obtain ⟨z,hz⟩:=dv (show 7 ≤ H by omega) t
    unfold row at eq; omega
  · obtain ⟨z,hz⟩:=Nat.pow_dvd_pow 2 (show 7 ≤ m by omega)
    unfold row at eq; omega

private theorem guard26 (k : ℕ) : ¬ TriplingDepthThreeRationalCovered (row k) := by
  rintro ⟨d,u,_,hb,eq⟩; obtain ⟨rfl,rfl⟩:=split0 hb; norm_num [row] at eq; omega

private theorem guard27 (k : ℕ) : ¬ TriplingD4ReserveEndpointCovered (row k) := by
  rintro ⟨d,s,w,R,h,t,hd,_,_,hb,_⟩; have := depth0 hb; omega

private theorem guard28 (k : ℕ) : ¬ TriplingResonantPhaseThreeMinusEightOneCovered (row k) := by
  rintro ⟨E,_,_,hb⟩
  clear * -hb
  have odd : row k % 2=1 := by unfold row; omega
  omega

private theorem guard29 (k : ℕ) : ¬ TriplingD4ReserveEvenSwapCovered (row k) := by
  rintro ⟨d,j,w,R,h,t,hd,_,_,hb,_⟩; have := depth0 hb; omega

private theorem guard30 (k : ℕ) : ¬ TriplingResonantPhaseThreeMinusEightZeroHighCovered (row k) := by
  rintro ⟨E,_,_,_,hb⟩
  clear * -hb
  have mod : row k % 32=19 := by unfold row; omega
  omega

private theorem guard31 (k : ℕ) : ¬ TriplingDepthThreeFiveCycleCovered (row k) := by
  rintro ⟨d,u,v,_,hb,eq,hy⟩; obtain ⟨rfl,rfl⟩:=split0 hb; norm_num [row] at eq hy; omega

private theorem guard32 (k : ℕ) : ¬ TriplingLowerZeroMinusOneCovered (row k) := by
  rintro ⟨d,u,hb,_,_,h|h⟩ <;> have hr:=h.1 <;> clear * -hr
  · change (2^95*row k)%3^62=59138282527480054686699413969+3^60 at hr
    norm_num [row] at hr; omega
  · change (2^95*row k)%3^62=61929469903625977551838142081+3^60 at hr
    norm_num [row] at hr; omega

private theorem guard33 (k : ℕ) : ¬ TriplingLowerDepth31Offset6133Covered (row k) := by
  rintro ⟨j,G,X,hb,_⟩; norm_num [row] at hb; omega

private theorem guard34 (k : ℕ) : ¬ TriplingLowerCommonPrefixCovered (row k) := by
  rintro ⟨d,D,u,G,X,_,ph,hb,_,hG,_,eq⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  obtain ⟨z,hz⟩:=dv (show 10 ≤ G by clear * -hG; omega) X
  rcases ph with rfl|rfl
  · change 2187*row k+6133=2^G*X at eq
    clear * -eq hz
    unfold row at eq; omega
  · change 6561*row k+12509=2^G*X at eq
    clear * -eq hz
    unfold row at eq; omega

end CollatzConjecture.E4HardRemaining

namespace CollatzConjecture.E4HardRemaining
set_option maxHeartbeats 3000000
private theorem guard8 (k : ℕ) : ¬TriplingTwoOddFreeRunCovered (row k) := by
  rintro ⟨d,D,u,g,G,X,j,y,ph,hb,hg,hG,e,_⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  have bound : g ≤ 9 := by
    by_contra! hi
    obtain ⟨z,hz⟩:=Nat.pow_dvd_pow 2 (show 10 ≤ g by omega)
    obtain ⟨s,hs⟩:=dv (show 10 ≤ G by omega) X
    rcases ph with rfl|rfl <;> norm_num [triplingTwoOddShallowOffset,row] at e <;> omega
  obtain ⟨z,hz⟩:=dv hG X
  rcases ph with rfl|rfl <;> interval_cases g <;> norm_num [triplingTwoOddShallowOffset,row] at e hz <;> omega
end CollatzConjecture.E4HardRemaining

namespace CollatzConjecture.E4HardRemaining
set_option maxHeartbeats 150000
set_option maxRecDepth 50000
private theorem noClock {k d δ u g v : ℕ} (bd : δ<2) (lo : 2 ≤ g) (hi : g ≤ 4)
    (hb : row k=2^d*u) (hv : Odd v) (eq : 3^(d+2+δ)*u=1+2^g*v) : False := by
  obtain ⟨rfl,rfl⟩:=split0 hb
  have := clock (by omega : 0+2+δ=2 ∨ 0+2+δ=3) lo hv eq
  omega
private theorem noDyadicRow {k t : ℕ} (r : TriplingDyadicCycleRow) (hd : 1 ≤ r.depth)
    (eq : r.target.value t=row k) : False := by
  have a:= dv (show 1 ≤ r.depth+r.lift by omega) t
  have b:= dv hd r.anchor
  have even : 2 ∣ r.target.value t := by
    simpa [TriplingSignedLift.value,TriplingDyadicCycleRow.target,TriplingSignedLift.stride] using Nat.dvd_sub a b
  rw [eq] at even
  clear * -even
  unfold row at even; omega
private theorem guard77 (k : ℕ) : ¬ TriplingShortDyadicCycleCovered (row k) := by
  rintro ⟨r,hr,t,_,eq⟩
  have tt : triplingShortDyadicCycleRows.all (fun p => decide (1 ≤ p.depth)) = true := by decide
  exact noDyadicRow r (of_decide_eq_true (List.all_eq_true.mp tt r hr)) eq

private theorem guard78 (k : ℕ) : ¬ TriplingClockTwoEvenTailCovered (row k) := by
  rintro ⟨r,hr,t,_,eq⟩
  have tt : triplingClockTwoEvenTailRows.all (fun p => decide (1 ≤ p.depth)) = true := by decide
  exact noDyadicRow r (of_decide_eq_true (List.all_eq_true.mp tt r hr)) eq

private theorem guard79 (k : ℕ) : ¬ TriplingClocksThreeFourTailCovered (row k) := by
  rintro ⟨r,hr,t,_,eq⟩
  have tt : triplingClocksThreeFourRows.all (fun p => decide (1 ≤ p.depth)) = true := by decide
  exact noDyadicRow r (of_decide_eq_true (List.all_eq_true.mp tt r hr)) eq

private theorem guard80 (k : ℕ) : ¬ TriplingClockTwoObstructionFifthsCovered (row k) := by
  rintro ⟨j,e,_⟩; clear * -e; unfold row at e; omega

private theorem guard81 (k : ℕ) : ¬ TriplingLowSecondaryCovered (row k) := by
  rintro ⟨d,δ,g,s,u,v,w,_,bd,lo,hi,hb,hv,_,eq,_⟩; exact noClock bd lo hi hb hv eq

private theorem guard82 (k : ℕ) : ¬ TriplingPhaseSixRelayCovered (row k) := by
  rintro ⟨d,u,v,hb,hd,_⟩; have d0 := depth0 hb; clear * -d0 hd; omega

private theorem guard84 (k : ℕ) : ¬ TriplingPhaseSixClockFourRelayCovered (row k) := by
  rintro ⟨d,u,v,s,w,hb,hd,_⟩; have d0 := depth0 hb; clear * -d0 hd; omega

private theorem guard85 (k : ℕ) : ¬ TriplingPhaseSixRelayFifthsCovered (row k) := by
  rintro ⟨d,u,v,z,U,t,hb,hd,_⟩; have d0 := depth0 hb; clear * -d0 hd; omega

private theorem guard88 (k : ℕ) : ¬ TriplingPhaseSixThreeHighGapCovered (row k) := by
  rintro ⟨d,u,v,z,h,q,hb,hd,_⟩; have d0 := depth0 hb; clear * -d0 hd; omega

private theorem guard83 (k : ℕ) : ¬ TriplingClockTwoFourQuarterCovered (row k) := by
  rintro ⟨j,e,_⟩; clear * -e; unfold row at e; omega

private theorem guard86 (k : ℕ) : ¬ TriplingLowSecondaryFreeTwoCovered (row k) := by
  rintro ⟨d,δ,g,s,u,v,w,_,bd,lo,hi,hb,hv,_,eq,_⟩; exact noClock bd lo hi hb hv eq

private theorem guard87 (k : ℕ) : ¬ TriplingLowSecondaryWidthOneDispatchCovered (row k) := by
  rintro (h|(h|⟨h,_⟩)|h|h)
  · obtain ⟨d,δ,g,s,u,v,w,j,t,_,bd,lo,hi,hb,hv,_,eq,_⟩:=h
    exact noClock bd lo hi hb hv eq
  · obtain ⟨d,δ,g,s,u,v,w,j,t,_,bd,lo,hi,hb,hv,eq,_⟩:=h
    exact noClock bd lo hi hb hv eq
  · clear * -h; unfold row at h; omega
  · obtain ⟨d,δ,g,s,u,v,w,j,t,_,bd,lo,hi,hb,hv,eq,_⟩:=h
    exact noClock bd lo hi hb hv eq
  · obtain ⟨d,δ,g,s,u,v,w,j,t,_,bd,lo,hi,hb,hv,_,eq,_⟩:=h
    exact noClock bd lo hi hb hv eq

private theorem guard89 (k : ℕ) : ¬ TriplingLowClockContractingDispatchCovered (row k) := by
  rintro (⟨_,eq⟩|h)
  · clear * -eq; norm_num [row] at eq; omega
  rcases h with ⟨j,e,_⟩|⟨j,e,_⟩|⟨d,u,v,z,hb,hd,_⟩
  · clear * -e; unfold row at e; omega
  · clear * -e; unfold row at e; omega
  · have d0 := depth0 hb; clear * -d0 hd; omega

end CollatzConjecture.E4HardRemaining

namespace CollatzConjecture.E4HardRemaining
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
private theorem remainingCore (k : ℕ)
    (h0 : ¬ TriplingAdjacentMixedCovered (row k))
    (h1 : ¬ TriplingSecondaryUpperReturnCovered (row k))
    (h2 : ¬ TriplingShortEqualSignedCovered (row k))
    (h3 : ¬ TriplingTwoOddUpperPrefixCovered (row k))
    (h4 : ¬ TriplingUpperPrefixFreeCovered (row k))
    (h5 : ¬ TriplingTwoOddShallowPrefixCovered (row k))
    (h6 : ¬ TriplingTwoOddShallowFreeCovered (row k))
    (h7 : ¬ TriplingIntegerAnchorTwoOddCovered (row k))
    (h8 : ¬ TriplingTwoOddFreeRunCovered (row k))
    (h9 : ¬ TriplingTwoOddG4RationalCovered (row k))
    (h10 : ¬ TriplingG10RationalPhaseCovered (row k))
    (h11 : ¬ TriplingG2G4NegativeCovered (row k))
    (h12 : ¬ TriplingG2G4MixedCovered (row k))
    (h13 : ¬ TriplingG2G4OddRunCovered (row k))
    (h14 : ¬ TriplingG2G4PositiveCovered (row k))
    (h15 : ¬ TriplingG2G4OddRunBandsCovered (row k))
    (h16 : ¬ TriplingG2G4ScaledPositiveCovered (row k))
    (h17 : ¬ TriplingTwoOddG5PositiveCovered (row k))
    (h18 : ¬ TriplingResonantDepthZeroCovered (row k))
    (h19 : ¬ TriplingAboveReferenceGeneralCovered (row k))
    (h20 : ¬ TriplingResonantInverseCovered (row k))
    (h21 : ¬ TriplingTwoOddAlternateCovered (row k))
    (h22 : ¬ TriplingResonantShortPhaseCovered (row k))
    (h23 : ¬ TriplingResonantPhaseThreeDeepSwapCovered (row k))
    (h24 : ¬ TriplingResonantDepthOneRationalCovered (row k))
    (h25 : ¬ TriplingDepthThreePositiveCovered (row k))
    (h26 : ¬ TriplingDepthThreeRationalCovered (row k))
    (h27 : ¬ TriplingD4ReserveEndpointCovered (row k))
    (h28 : ¬ TriplingResonantPhaseThreeMinusEightOneCovered (row k))
    (h29 : ¬ TriplingD4ReserveEvenSwapCovered (row k))
    (h30 : ¬ TriplingResonantPhaseThreeMinusEightZeroHighCovered (row k))
    (h31 : ¬ TriplingDepthThreeFiveCycleCovered (row k))
    (h32 : ¬ TriplingLowerZeroMinusOneCovered (row k))
    (h33 : ¬ TriplingLowerDepth31Offset6133Covered (row k))
    (h34 : ¬ TriplingLowerCommonPrefixCovered (row k))
    (h35 : ¬ TriplingLowerPositiveCofactor151Covered (row k))
    (h36 : ¬ TriplingLowerPositiveEarlierCofactorCovered (row k))
    (h37 : ¬ TriplingLowerPositiveCofactor148MixedTerminalCovered (row k))
    (h38 : ¬ TriplingLowerPhaseThirtyFour149Covered (row k))
    (h39 : ¬ TriplingLowerPhaseThirtyFour149LongPhaseOneCovered (row k))
    (h40 : ¬ TriplingLowerPhaseThirtyFour149FreeAtSevenCovered (row k))
    (h41 : ¬ TriplingLowerPhaseThirtyFour149SecondaryCovered (row k))
    (h42 : ¬ TriplingLowerPhaseThirtyFour149DepthOnePositiveCovered (row k))
    (h43 : ¬ TriplingLowerPhaseThirtyFour149DepthOneEvenGapFreeCovered (row k))
    (h44 : ¬ TriplingLowerPhaseThirtyFour149DepthOneHalfCovered (row k))
    (h45 : ¬ TriplingLowerPhaseThirtyFour149FreeNeighborCovered (row k))
    (h46 : ¬ TriplingLowerPhaseThirtyFour149HighRationalCovered (row k))
    (h47 : ¬ TriplingLowerPhaseThirtyFour149PairedRationalCovered (row k))
    (h48 : ¬ TriplingLowerPhaseThirtyFour149ProtectedTwoCovered (row k))
    (h49 : ¬ TriplingLowerPhaseThirtyFour149ChargedHalfCovered (row k))
    (h50 : ¬ TriplingLowerPhaseThirtyFour149SmallRationalCovered (row k))
    (h51 : ¬ TriplingLowerPhaseThirtyFour149ProtectedSecondaryCovered (row k))
    (h52 : ¬ TriplingLowerPhaseThirtyFour149SecondaryNearOneCovered (row k))
    (h53 : ¬ TriplingLowerPhaseThirtyFour149LocalConvergenceCovered (row k))
    (h54 : ¬ TriplingLowerPhaseThirtyFour149DepthOneQuarterCovered (row k))
    (h55 : ¬ TriplingLowerPhaseThirtyFour149DepthOneCompanionCovered (row k))
    (h56 : ¬ TriplingLowerPhaseThirtyFour149DepthOneRankCovered (row k))
    (h57 : ¬ TriplingLowerPhaseThirtyFour149DepthOneSmallReturnCovered (row k))
    (h58 : ¬ TriplingLowerPhaseThirtyFour149DepthOnePrecisionCovered (row k))
    (h59 : ¬ TriplingLowerPhaseThirtyFour149DepthOneEvenLiftCovered (row k))
    (h60 : ¬ TriplingLowerPhaseThirtyFour148QuarterCovered (row k))
    (h61 : ¬ TriplingLowerPhaseThirtyFour149DepthOneAdjacentDescentCovered (row k))
    (h62 : ¬ TriplingLowerPhaseThirtyFour149DepthOneTerminalCovered (row k))
    (h63 : ¬ TriplingLowerPhaseThirtyFour149DepthOneGapTerminalCovered (row k))
    (h64 : ¬ TriplingLowerPhaseThirtyFour149ShortSecondaryCovered (row k))
    (h65 : ¬ TriplingLowerPhaseThirtyFour149ShortSecondaryFreeCovered (row k))
    (h66 : ¬ TriplingLowerPhaseThirtyFour149PaidLandingCovered (row k))
    (h67 : ¬ TriplingLowerPhaseThirtyFour149ShortSecondaryFourFreeCovered (row k))
    (h68 : ¬ TriplingLowerPhaseThirtyFour149ShiftedFreeCovered (row k))
    (h69 : ¬ TriplingLowerPhaseThirtyFour149SingleHalvingCovered extendedTriplingWeight (row k))
    (h70 : ¬ TriplingLowerPowerTwoTerminalCovered (row k))
    (h71 : ¬ TriplingClockTwentyNineAffineCovered (row k))
    (h72 : ¬ TriplingClockTwentyNineZeroAttachmentCovered (row k))
    (h73 : ¬ TriplingClockTwentyNinePositiveTailCovered (row k))
    (h74 : ¬ TriplingClockTwentyNineIntermediatePositiveCovered (row k))
    (h75 : ¬ TriplingLowerPhaseThirtyFour149DepthOneMinusEightCovered (row k))
    (h76 : ¬ TriplingLowerPhaseThirtyFour149DepthOneOutsideCharge (row k))
    (h77 : ¬ TriplingShortDyadicCycleCovered (row k))
    (h78 : ¬ TriplingClockTwoEvenTailCovered (row k))
    (h79 : ¬ TriplingClocksThreeFourTailCovered (row k))
    (h80 : ¬ TriplingClockTwoObstructionFifthsCovered (row k))
    (h81 : ¬ TriplingLowSecondaryCovered (row k))
    (h82 : ¬ TriplingPhaseSixRelayCovered (row k))
    (h83 : ¬ TriplingClockTwoFourQuarterCovered (row k))
    (h84 : ¬ TriplingPhaseSixClockFourRelayCovered (row k))
    (h85 : ¬ TriplingPhaseSixRelayFifthsCovered (row k))
    (h86 : ¬ TriplingLowSecondaryFreeTwoCovered (row k))
    (h87 : ¬ TriplingLowSecondaryWidthOneDispatchCovered (row k))
    (h88 : ¬ TriplingPhaseSixThreeHighGapCovered (row k))
    (h89 : ¬ TriplingLowClockContractingDispatchCovered (row k)) : TriplingJointReturnRemaining (row k) := by
  refine ⟨h0,h1,h2,h3,h4,h5,h6,h7,(by unfold row; omega),h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81,h82,h83,h84,h85,h86,h87,h88,h89,?_⟩
  let b:=row k
  let v:=(27*row k-1)/512
  let t:=(row k-3)/16
  have phase : triplingFiniteUpperPhase 0 (row k)=3 := by
    change (if (3^0 * row k)%4=1 then 0+2 else 0+3)=3
    have hr : row k%4=3 := by unfold row; omega
    simp [hr]
  have parameter : TriplingFiniteUpperParameters (row k) 0 (row k) 9 v := by
    refine ⟨by decide,by simp,⟨row k/2,?_⟩,by decide,⟨v/2,?_⟩,?_⟩
    · unfold row; omega
    · dsimp [v,row]; omega
    · rw [phase]; dsimp [v,row]; omega
  refine ⟨0,row k,9,v,4,t,4,5,parameter,?_⟩
  rw [phase]
  have hr : row k%4=3 := by unfold row; omega
  simp only [hr]
  refine ⟨by decide,by decide,?_,?_,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | decide
    | dsimp [TriplingEarlySharedCovered]; intro ⟨i,hi,he,hc⟩; fin_cases i <;> contradiction
    | dsimp [TriplingEarlySharedChargeCovered]; omega
    | intro h; omega
    | dsimp [t,row]; omega
    | exact ⟨t/2,by dsimp [t,row]; omega⟩
end CollatzConjecture.E4HardRemaining

namespace CollatzConjecture.E4HardRemaining
private theorem remaining (k : ℕ) : TriplingJointReturnRemaining (row k) :=
  remainingCore k (guard0 k) (guard1 k) (guard2 k) (guard3 k) (guard4 k) (guard5 k) (guard6 k) (guard7 k) (guard8 k) (guard9 k) (guard10 k) (guard11 k) (guard12 k) (guard13 k) (guard14 k) (guard15 k) (guard16 k) (guard17 k) (guard18 k) (guard19 k) (guard20 k) (guard21 k) (guard22 k) (guard23 k) (guard24 k) (guard25 k) (guard26 k) (guard27 k) (guard28 k) (guard29 k) (guard30 k) (guard31 k) (guard32 k) (guard33 k) (guard34 k) (guard35 k) (guard36 k) (guard37 k) (guard38 k) (guard39 k) (guard40 k) (guard41 k) (guard42 k) (guard43 k) (guard44 k) (guard45 k) (guard46 k) (guard47 k) (guard48 k) (guard49 k) (guard50 k) (guard51 k) (guard52 k) (guard53 k) (guard54 k) (guard55 k) (guard56 k) (guard57 k) (guard58 k) (guard59 k) (guard60 k) (guard61 k) (guard62 k) (guard63 k) (guard64 k) (guard65 k) (guard66 k) (guard67 k) (guard68 k) (guard69 k) (guard70 k) (guard71 k) (guard72 k) (guard73 k) (guard74 k) (guard75 k) (guard76 k) (guard77 k) (guard78 k) (guard79 k) (guard80 k) (guard81 k) (guard82 k) (guard83 k) (guard84 k) (guard85 k) (guard86 k) (guard87 k) (guard88 k) (guard89 k)
end CollatzConjecture.E4HardRemaining

namespace CollatzConjecture.E4HardRemaining

theorem actual (C : ℕ) (deep : 1099511627776 ∣ C)
    (trit : C%387420489=309860722) :
    let B := (2048*C-509)/81
    TriplingJointReturnRemaining B ∧ ¬TriplingShallowAdaptiveCovered B ∧
      shallowAdaptiveTriplingWeight B=B := by
  let seed : ℕ := 177013263173681152000
  let stride : ℕ := 425973332494163902464
  have bin : C ≡ seed [MOD 1099511627776] := by
    exact deep.modEq_zero_nat.trans (by decide)
  have tern : C ≡ seed [MOD 387420489] := by
    change C%387420489=seed%387420489
    simpa only [show seed%387420489=309860722 by decide] using trit
  have eq := (Nat.modEq_and_modEq_iff_modEq_mul (m:=1099511627776) (n:=387420489) (by decide)).mp ⟨bin,tern⟩
  change C%stride=seed%stride at eq
  rw [show seed%stride=seed by decide] at eq
  let j:=C/stride
  have rep : seed+stride*j=C := eq ▸ Nat.mod_add_div C stride
  have hb : (2048*C-509)/81=row j := by clear * - rep; unfold row; dsimp [seed,stride] at rep; omega
  change TriplingJointReturnRemaining _ ∧ ¬TriplingShallowAdaptiveCovered _ ∧ shallowAdaptiveTriplingWeight _=_
  rw [hb]
  exact ⟨remaining _,shallow _,light _⟩


/-- The remaining phase is occupied at height 40 for every cofactor below. -/
theorem height_forty (n : ℕ) :
    let u := 935833603+1549681956*n
    let C := 2^40*u
    let B := (2048*C-509)/81
    Odd u ∧ (3^40*u)%4=3 ∧ C%387420489=309860722 ∧
    TriplingJointReturnRemaining B ∧ ¬TriplingShallowAdaptiveCovered B ∧
    shallowAdaptiveTriplingWeight B=B := by
  let u:=935833603+1549681956*n
  change Odd u ∧ (3^40*u)%4=3 ∧ (2^40*u)%387420489=309860722 ∧ _
  have r : (2^40*u)%387420489=309860722 := by dsimp [u];omega
  exact ⟨Nat.odd_iff.mpr (by dsimp [u];omega),by dsimp [u];omega,r,actual (2^40*u) ⟨u,rfl⟩ r⟩
#print axioms actual
#print axioms height_forty
end CollatzConjecture.E4HardRemaining


namespace CollatzConjecture.E4HardRemaining
open Function

private theorem trit {s : ℕ} (charge : (10+9216*s)%4782969=4782952) :
    (1+729*s)%387420489=309860722 := by
  have d:=Nat.mod_add_div (10+9216*s) 4782969
  rw [charge] at d
  have eqn : 1024*(1+729*s)=81*(10+9216*s)+214 := by ring
  have m : 1024*(1+729*s) ≡ 1024*309860722 [MOD 387420489] := by
    change _%387420489=_%387420489
    rw [eqn,←d];omega
  exact Nat.ModEq.cancel_left_of_coprime
    (by decide : Nat.gcd 387420489 1024=1) m

private theorem row_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ) :
    (P (19+9216*t) ↔ P (9*(19+9216*t)-1)) ↔
    (P (17+7776*t) ↔ P (16+7776*t)) := by
  obtain ⟨a,b,_,_⟩ := TriplingLowerFirstDepthZeroFrontier.row_orbits (32*t)
  have stable (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply];exact (hp x).trans (ih _)
  have l := stable 5 (19+288*(32*t))
  have r := stable 5 (9*(19+288*(32*t))-1)
  rw [a] at l
  rw [b] at r
  have norm : 19+288*(32*t)=19+9216*t := by ring
  rw [norm] at l r
  rw [show 243*(32*t)=7776*t by ring] at l r
  exact ⟨fun c => l.symm.trans (c.trans r),fun c => l.trans (c.trans r.symm)⟩

private theorem reduce_exception {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (s : ℕ) (deep : 1099511627776∣1+729*s)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (19+18432*s)) :
    (P (19+18432*s) ↔ P (9*(19+18432*s)-1)) ↔ (P (9*(1+729*s)-1) ↔ P 1) := by
  let C:=1+729*s
  let B:=19+18432*s
  have stable (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply];exact (hp x).trans (ih _)
  have left : shortcutStep^[11] B=9*C-1 := by
    rw [show B=19+2^11*(9*s) by dsimp [B];ring,shortcutIterate_add_pow,
      show shortcutStep^[11] 19=8 by decide,show shortcutSlope 11 19=729 by decide]
    dsimp [C];omega
  have right : shortcutStep^[11] (9*B-1)=C := by
    rw [show 9*B-1=170+2^11*(81*s) by dsimp [B];omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide]
    dsimp [C];omega
  obtain ⟨u,hu⟩ := (show 4∣1099511627776 by decide).trans deep
  have co : C=4*u := hu
  have c4 : shortcutStep^[2] C=u := by
    rw [co,show 4*u=0+2^2*u by ring,shortcutIterate_add_pow,
      show shortcutStep^[2] 0=0 by decide,show shortcutSlope 2 0=1 by decide];omega
  have paid := TriplingInitialInterval38.initial_interval hp shallowAdaptiveTriplingWeight_compatible below
    (show 0<u by clear * -hu;omega)
    (lt_of_lt_of_le (show 38*u < 19+18432*s by clear * -hu;omega)
      ((extendedTriplingWeight_ge _).trans (shallowAdaptiveTriplingWeight_compatible.1 _)))
  have l := stable 11 B
  have r := stable 11 (9*B-1)
  have coPaid := stable 2 C
  rw [left] at l
  rw [right] at r
  rw [c4] at coPaid
  have p:=r.trans (coPaid.trans paid)
  exact ⟨fun f => l.symm.trans (f.trans p),fun f => l.trans (f.trans p.symm)⟩

/-- The entire 32-divisible portion of the original light, remaining row is
equivalent to paying one endpoint on the specified cofactor phase. -/
theorem width_iff_one_endpoint {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ t, let B := 19+9216*t
      shallowAdaptiveTriplingWeight B=B → ¬TriplingShallowAdaptiveCovered B →
      TriplingJointReturnRemaining B → TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B →
      (P B ↔ P (9*B-1))) ↔
    (∀ s, let C := 1+729*s
      1099511627776∣C → (10+9216*s)%4782969=4782952 →
      (∃ h u : ℕ, C=2^h*u ∧ Odd u ∧ (3^h*u)%4=3) →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (19+18432*s) →
      (P (9*C-1) ↔ P 1)) := by
  constructor
  · intro all s
    dsimp only
    intro hd tr _ below
    have act := actual _ hd (trit tr)
    have b : (2048*(1+729*s)-509)/81=19+18432*s := by clear * - s;omega
    dsimp only at act
    rw [b] at act
    have h := all (2*s)
    dsimp only at h
    rw [show 19+9216*(2*s)=19+18432*s by ring] at h
    exact (reduce_exception hp s hd below).mp (h act.2.2 act.2.1 act.1 below)
  · intro exc t
    dsimp only
    intro _ _ _ below
    by_cases inside : ∃ s : ℕ, t=2*s ∧ 1099511627776∣1+729*s ∧
      (10+9216*s)%4782969=4782952 ∧
      ∃ z u : ℕ, 1+729*s=2^z*u ∧ Odd u ∧ (3^z*u)%4=3
    · obtain ⟨s,rfl,hd,tr,phase⟩:=inside
      rw [show 19+9216*(2*s)=19+18432*s by ring] at below ⊢
      exact (reduce_exception hp s hd below).mpr (exc s hd tr phase below)
    · exact (row_labels hp t).mpr (TriplingLowerFirstEvenSector.agreement_at_multiples_of_32 hp t inside below)

#print axioms width_iff_one_endpoint
end CollatzConjecture.E4HardRemaining
