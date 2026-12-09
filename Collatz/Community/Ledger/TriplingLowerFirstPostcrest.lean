import Collatz.Ledger.TriplingJointReturnClosure
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Community.Ledger.TriplingLowerFirstReturnThreshold
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! Prescribed finite itineraries on compact lower-first parents. -/


namespace CollatzConjecture.TriplingPostcrestGuard
set_option maxHeartbeats 2000000
private abbrev row (k : ℕ) := 1120845312300225805926646042672886394070058412359658203782095242375749480811640280285979479410734027616353632179182759345379986965010723377020466418261067375804278223391183493275082584591288051084494441228048307 + 1583124941213171792928643726602641192477978837007268979270963135114539601285431766008754107969241796336063724093725805075568193862550319425465097439961355537267785639089039791826806763848270932930117411153117184 * k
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
    (eq : 3^D*row k=1+2^g*w) : D=3 ∧ g=5 := by
  obtain ⟨x,hx⟩:=dv hg w
  obtain ⟨z,hz⟩:=hw
  rcases ph with rfl|rfl
  · norm_num [row] at eq; omega
  refine ⟨rfl,?_⟩
  by_cases hi : 6≤g
  · obtain ⟨t,ht⟩:=dv hi w
    norm_num [row] at eq; omega
  have bound : g≤5 := by omega
  interval_cases g <;> norm_num [row] at eq <;> omega
end CollatzConjecture.TriplingPostcrestGuard

namespace CollatzConjecture.TriplingPostcrestGuard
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
end CollatzConjecture.TriplingPostcrestGuard

namespace CollatzConjecture.TriplingPostcrestGuard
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

end CollatzConjecture.TriplingPostcrestGuard

namespace CollatzConjecture.TriplingPostcrestGuard
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
private theorem secondary_two : triplingSecondaryUpperFirstDepth 2=3 := rfl
private theorem secondary_three : triplingSecondaryUpperFirstDepth 3=4 := rfl
private theorem shallow_offset (g : ℕ) : triplingTwoOddShallowOffset g=5*2^g-9 := rfl

private theorem guard0 (k : ℕ) : ¬ TriplingAdjacentMixedCovered (row k) := by
  rintro ⟨d,u,hd,_,hb,_⟩; have := depth0 hb; omega

private theorem guard1 (k : ℕ) : ¬ TriplingSecondaryUpperReturnCovered (row k) := by
  rintro ⟨d,D,u,v,H,X,_,hD,hb,hv,_,eq,_⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  rcases hD with rfl|rfl <;> have hg := clock (by omega) (by decide) hv eq <;> rcases hg with ⟨h1,h2⟩ <;> norm_num [secondary_two,secondary_three] at *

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
    exact (by decide : ¬ ((triplingUpperHalvingExcess 3 = 0 ∧ 5 = triplingUpperHalvingClock 3 + 2) ∨
      (triplingUpperHalvingExcess 3 = 1 ∧ 5 = triplingUpperHalvingClock 3))) cl

private theorem guard5 (k : ℕ) : ¬ TriplingTwoOddShallowPrefixCovered (row k) := by
  rintro ⟨d,D,u,g,G,X,_,ph,hb,hg,hG,_,e⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  obtain ⟨z,hz⟩:=dv (show 9 ≤ G by omega) X
  rcases ph with rfl|rfl <;> rcases hg with rfl|rfl <;> norm_num [shallow_offset,secondary_two,secondary_three,row] at e <;> omega

private theorem guard6 (k : ℕ) : ¬ TriplingTwoOddShallowFreeCovered (row k) := by
  rintro ⟨d,D,u,g,v,G,X,_,ph,hb,e,cl,hX,ex⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  have bound : g ≤ 5 := by
    by_contra! far
    obtain ⟨z,hz⟩:=dv (show 6 ≤ g by omega) v
    rcases ph with rfl|rfl <;> norm_num [row] at e <;> omega
  obtain ⟨z,hz⟩:=hX
  rcases ph with rfl|rfl <;> interval_cases g <;> first
    | change none = some G at cl; contradiction
    | change some 11 = some G at cl; cases cl; norm_num [shallow_offset,row] at ex; omega
    | change some 12 = some G at cl; cases cl; norm_num [shallow_offset,row] at ex; omega
    | change some 7 = some G at cl; cases cl; norm_num [shallow_offset,row] at ex; omega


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
  have eq : row k%128=51 := by unfold row; omega
  rw [eq] at small
  rcases ph with rfl|rfl <;> rcases hg with rfl|rfl <;> revert small <;> decide
end CollatzConjecture.TriplingPostcrestGuard

namespace CollatzConjecture.TriplingPostcrestGuard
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

end CollatzConjecture.TriplingPostcrestGuard

namespace CollatzConjecture.TriplingPostcrestGuard
set_option maxHeartbeats 3000000
private theorem guard8 (k : ℕ) : ¬TriplingTwoOddFreeRunCovered (row k) := by
  rintro ⟨d,D,u,g,G,X,j,y,ph,hb,hg,hG,e,_,_,_,p,exc,cl⟩
  obtain ⟨rfl,rfl⟩:=split0 hb
  have bound : g ≤ 5 := by
    by_contra! hi
    obtain ⟨z,hz⟩:=Nat.pow_dvd_pow 2 (show 6 ≤ g by omega)
    obtain ⟨s,hs⟩:=dv (show 6 ≤ G by omega) X
    rcases ph with rfl|rfl <;> norm_num [shallow_offset,row] at e <;> omega
  have ⟨D3,g5⟩ : D=3 ∧ g=5 := by
    obtain ⟨z,hz⟩:=dv hG X
    rcases ph with rfl|rfl <;> interval_cases g <;> norm_num [shallow_offset,row] at e hz ⊢ <;> omega
  subst D;subst g
  have G7 : G=7 := by
    by_contra h
    obtain ⟨z,hz⟩:=dv (show 8 ≤ G by omega) X
    norm_num [shallow_offset,row] at e
    omega
  have pc : p.clock=6 := by omega
  have seed:=p.seed_lt
  have eq:=p.residue
  have slope:=p.slope
  rw [pc] at seed eq slope
  norm_num at seed eq
  have ss : p.seed=51 := by omega
  rw [ss,exc] at slope
  revert slope
  decide
end CollatzConjecture.TriplingPostcrestGuard

namespace CollatzConjecture.TriplingPostcrestGuard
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
    change 2 ∣ 2^(r.depth+r.lift)*3^0*t - 2^r.depth*r.anchor
    simpa only [pow_zero,pow_one,mul_one] using Nat.dvd_sub a b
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

end CollatzConjecture.TriplingPostcrestGuard

namespace CollatzConjecture.TriplingPostcrestGuard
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
  let v:=(27*row k-1)/32
  let t:=(row k-3)/16
  have phase : triplingFiniteUpperPhase 0 (row k)=3 := by
    change (if (3^0 * row k)%4=1 then 0+2 else 0+3)=3
    have hr : row k%4=3 := by unfold row; omega
    simp [hr]
  have parameter : TriplingFiniteUpperParameters (row k) 0 (row k) 5 v := by
    refine ⟨by decide,by simp,⟨row k/2,?_⟩,by decide,⟨v/2,?_⟩,?_⟩
    · unfold row; omega
    · dsimp [v,row]; omega
    · rw [phase]; dsimp [v,row]; omega
  refine ⟨0,row k,5,v,4,t,4,5,parameter,?_⟩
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
end CollatzConjecture.TriplingPostcrestGuard

namespace CollatzConjecture.TriplingPostcrestGuard
private theorem remaining (k : ℕ) : TriplingJointReturnRemaining (row k) :=
  remainingCore k (guard0 k) (guard1 k) (guard2 k) (guard3 k) (guard4 k) (guard5 k) (guard6 k) (guard7 k) (guard8 k) (guard9 k) (guard10 k) (guard11 k) (guard12 k) (guard13 k) (guard14 k) (guard15 k) (guard16 k) (guard17 k) (guard18 k) (guard19 k) (guard20 k) (guard21 k) (guard22 k) (guard23 k) (guard24 k) (guard25 k) (guard26 k) (guard27 k) (guard28 k) (guard29 k) (guard30 k) (guard31 k) (guard32 k) (guard33 k) (guard34 k) (guard35 k) (guard36 k) (guard37 k) (guard38 k) (guard39 k) (guard40 k) (guard41 k) (guard42 k) (guard43 k) (guard44 k) (guard45 k) (guard46 k) (guard47 k) (guard48 k) (guard49 k) (guard50 k) (guard51 k) (guard52 k) (guard53 k) (guard54 k) (guard55 k) (guard56 k) (guard57 k) (guard58 k) (guard59 k) (guard60 k) (guard61 k) (guard62 k) (guard63 k) (guard64 k) (guard65 k) (guard66 k) (guard67 k) (guard68 k) (guard69 k) (guard70 k) (guard71 k) (guard72 k) (guard73 k) (guard74 k) (guard75 k) (guard76 k) (guard77 k) (guard78 k) (guard79 k) (guard80 k) (guard81 k) (guard82 k) (guard83 k) (guard84 k) (guard85 k) (guard86 k) (guard87 k) (guard88 k) (guard89 k)
end CollatzConjecture.TriplingPostcrestGuard


namespace CollatzConjecture.TriplingPostcrestParity
open Function

private theorem slope_last (n x : ℕ) : shortcutSlope (n+1) x =
    shortcutSlope n x * (if Even (shortcutStep^[n] x) then 1 else 3) := by
  induction n generalizing x with
  | zero => by_cases ev : Even x <;> simp [shortcutSlope,ev]
  | succ n ih => rw [shortcutSlope, ih, shortcutSlope, iterate_succ_apply];ring

/-- The postcrest offset is always a ternary unit. -/
private theorem slope_unit (n z : ℕ) : ∃ p : ℕ, shortcutSlope n z=3^p ∧
    (3^p*(z+1))%3 ≠ (2^n*(shortcutStep^[n] z))%3 := by
  induction n with
  | zero =>
    refine ⟨0,by simp [shortcutSlope],?_⟩
    simp only [pow_zero,one_mul,iterate_zero,id_eq];omega
  | succ n ih =>
    obtain ⟨p,sp,unit⟩ := ih
    let e := shortcutStep^[n] z
    by_cases ev : Even e
    · refine ⟨p,?_,?_⟩
      · rw [slope_last,sp];change 3^p*(if Even e then 1 else 3)=3^p;simp [ev]
      · have es : 2*shortcutStep e=e := by
          simp only [shortcutStep,ite_eq_left ev];rw [Nat.even_iff] at ev;omega
        rw [iterate_succ_apply',pow_succ];change (3^p*(z+1))%3 ≠ (2^n*2*shortcutStep e)%3
        rw [Nat.mul_assoc,es];exact unit
    · refine ⟨p+1,?_,?_⟩
      · rw [slope_last,sp,pow_succ];change 3^p*(if Even e then 1 else 3)=_;simp [ev]
      · have es : 2*shortcutStep e=3*e+1 := by
          simp only [shortcutStep,ite_eq_right ev];rw [Nat.even_iff] at ev;omega
        have nz : (2^n)%3 ≠ 0 := by
          intro bad
          exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero bad))
        rw [iterate_succ_apply',pow_succ,pow_succ]
        change ((3^p*3)*(z+1))%3 ≠ ((2^n*2)*shortcutStep e)%3
        rw [Nat.mul_assoc (2^n) 2 _,es]
        simpa [Nat.mul_mod,Nat.add_mod] using Ne.symm nz

/-- An integral CRT solution lands at the prescribed dyadic multiple and
has the initial dyadic residue of the itinerary seed. -/
private theorem landing {n z p k q y : ℕ} (slope : shortcutSlope n z=3^p)
    (kn : n≤k) (large : z+1≤q)
    (eqn : 3^p*q+2^n*(shortcutStep^[n] z)=3^p*(z+1)+2^k*y) :
    q-1 ≡ z [MOD 2^n] ∧ shortcutStep^[n] (q-1)=2^(k-n)*y := by
  have pk : 2^k=2^n*2^(k-n) := by rw [←pow_add];congr 1;omega
  have reduced := congrArg (·%2^n) eqn
  change (3^p*q+2^n*(shortcutStep^[n] z))%(2^n)=(3^p*(z+1)+2^k*y)%(2^n) at reduced
  rw [pk,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at reduced
  have cq : q ≡ z+1 [MOD 2^n] :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow n p) reduced
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add large).mp cq.symm
  have rep : q-1=z+2^n*t := by omega
  have cancel : 3^p*(z+1)+2^n*(shortcutStep^[n] z+3^p*t)=
      3^p*(z+1)+2^n*(2^(k-n)*y) := by
    calc
      _ = 3^p*q+2^n*(shortcutStep^[n] z) := by rw [ht];ring
      _ = _ := by rw [eqn,pk,Nat.mul_assoc]
  constructor
  · rw [rep]; exact Nat.modEq_iff_exists_eq_add (by omega : z ≤ z+2^n*t) |>.mpr ⟨t,rfl⟩ |>.symm
  · rw [rep,shortcutIterate_add_pow,slope]
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^n) (Nat.add_left_cancel cancel)


/-- Letters are in forward order. A true letter prescribes an odd step. -/
private def Follows : List Bool → ℕ → Prop
  | [], _ => True
  | b::w, x => x%2=b.toNat ∧ Follows w (shortcutStep x)

private theorem follows_snoc (w : List Bool) (b : Bool) (x : ℕ) :
    Follows (w++[b]) x ↔ Follows w x ∧ (shortcutStep^[w.length] x)%2=b.toNat := by
  induction w generalizing x with
  | nil => simp [Follows]
  | cons c w ih => simp only [List.cons_append,Follows,ih,List.length_cons,iterate_succ_apply];tauto

private theorem follows_slope {w : List Bool} {x : ℕ} (h : Follows w x) :
    shortcutSlope w.length x=3^(w.count true) := by
  induction w generalizing x with
  | nil => simp [shortcutSlope]
  | cons c w ih =>
    obtain ⟨first,tail⟩ := h
    cases c with
    | false =>
      have ev : Even x := Nat.even_iff.mpr first
      simp [shortcutSlope,ev,ih tail]
    | true =>
      have odd : ¬Even x := by change x%2=1 at first;rw [Nat.even_iff];omega
      simp [shortcutSlope,odd,ih tail,pow_succ,Nat.mul_comm]

private theorem lift_class (m a b x : ℕ) (ha : a < m) (hb : b < 2) :
    x%(m*2)=a+m*b ↔ ∃ t : ℕ, x=a+m*t ∧ t%2=b := by
  have small : a+m*b < m*2 := by interval_cases b <;> simp <;> omega
  constructor
  · intro h
    have eqn:=Nat.mod_add_div x (m*2)
    rw [h] at eqn
    refine ⟨b+2*(x/(m*2)),?_,?_⟩
    · calc
        x=_ := eqn.symm
        _=_ := by ring
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
  · rintro ⟨t,e,bit⟩
    have div:=Nat.mod_add_div t 2
    rw [bit] at div
    have rep : x=(a+m*b)+(m*2)*(t/2) := by
      calc
        x=a+m*t := e
        _=a+m*(b+2*(t/2)) := congrArg (fun v=>a+m*v) div.symm
        _=_ := by ring
    rw [rep,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

private theorem residue (w : List Bool) : ∃ a<2^w.length,
    ∀ x : ℕ, Follows w x ↔ x%2^w.length=a := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0,by decide,by intro x;simp [Follows,Nat.mod_one]⟩
  | append_singleton w b ih =>
    obtain ⟨a,ha,iff⟩ := ih
    let m:=2^w.length
    let e:=shortcutStep^[w.length] a
    let b' := (e+b.toNat)%2
    have bl : b'<2 := Nat.mod_lt _ (by decide)
    have aa : Follows w a := (iff a).mpr (Nat.mod_eq_of_lt ha)
    have sp:=follows_slope aa
    have om : (3^(w.count true))%2=1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
    have parity (t : ℕ) : (shortcutStep^[w.length] (a+m*t))%2=b.toNat ↔ t%2=b' := by
      change (shortcutStep^[w.length] (a+2^w.length*t))%2=b.toNat ↔ t%2=(e+b.toNat)%2
      rw [shortcutIterate_add_pow,sp]
      change (e+3^(w.count true)*t)%2=b.toNat ↔ _
      rw [Nat.add_mod,Nat.mul_mod,om,one_mul]
      have parityLaw (e t c : ℕ) (hc : c<2) :
          (e%2+t%2%2)%2=c ↔ t%2=(e+c)%2 := by omega
      exact parityLaw e t b.toNat (by cases b <;> decide)
    rw [List.length_append,List.length_singleton,pow_succ]
    refine ⟨a+m*b',?_,?_⟩
    · change a+m*b' < m*2
      rcases (show b'=0 ∨ b'=1 by omega) with h|h <;> rw [h] <;> dsimp [m] at * <;> omega
    · intro x
      rw [follows_snoc,lift_class m a b' x ha bl]
      constructor
      · rintro ⟨wh,last⟩
        have rem := (iff x).mp wh
        have eqn:=Nat.mod_add_div x m
        change x%m=a at rem
        rw [rem] at eqn
        exact ⟨x/m,eqn.symm,(parity _).mp (by simpa only [eqn] using last)⟩
      · rintro ⟨t,rfl,bit⟩
        exact ⟨(iff _).mpr (by change (a+m*t)%m=a;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]),
          (parity t).mpr bit⟩

/-- Each finite word specifies one dyadic class. Its return changes by its
ternary slope for each full dyadic block in the source. -/
private theorem word_residue (w : List Bool) : ∃ a<2^w.length,
    (∀ x : ℕ, Follows w x ↔ x%2^w.length=a) ∧
    shortcutSlope w.length a=3^(w.count true) ∧
    (∀ t : ℕ, shortcutStep^[w.length] (a+2^w.length*t)=
      shortcutStep^[w.length] a+3^(w.count true)*t) := by
  obtain ⟨a,ha,iff⟩:=residue w
  have sp:=follows_slope ((iff a).mpr (Nat.mod_eq_of_lt ha))
  exact ⟨a,ha,iff,sp,fun t=> (shortcutIterate_add_pow w.length a t).trans (by rw [sp])⟩

private theorem even_word_seed (w : List Bool) : ∃ a<2^(w.length+1),
    Even a ∧ Follows (false::w) a ∧
    ∀ x : ℕ, Follows (false::w) x ↔ x%2^(w.length+1)=a := by
  obtain ⟨a,ha,iff,_,_⟩ := word_residue (false::w)
  have f := (iff a).mpr (Nat.mod_eq_of_lt ha)
  exact ⟨a,ha,Nat.even_iff.mpr f.1,f,iff⟩

/-- The recursive word predicate gives precisely the parity at each recorded step. -/
private theorem follows_iff_getElem (w : List Bool) (x : ℕ) : Follows w x ↔
    ∀ i (hi : i<w.length), (shortcutStep^[i] x)%2=(w[i]).toNat := by
  induction w generalizing x with
  | nil => simp [Follows]
  | cons b w ih =>
    constructor
    · rintro ⟨head,tail⟩ i hi
      cases i with
      | zero => exact head
      | succ i =>
        rw [iterate_succ_apply]
        exact (ih _).mp tail i (by simpa using hi)
    · intro all
      refine ⟨all 0 (by simp),(ih _).mpr ?_⟩
      intro i hi
      have z := all (Nat.succ i) (by simpa using hi)
      change (shortcutStep^[i+1] x)%2=(w[i]).toNat at z
      rw [iterate_succ_apply] at z
      exact z

end CollatzConjecture.TriplingPostcrestParity

namespace CollatzConjecture.TriplingLowerFirstPostcrest

open Function

private theorem halve (h t : ℕ) : shortcutStep^[h] (2^h*t)=t := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc,iterate_succ_apply]
    simpa [shortcutStep,Nat.even_iff] using ih

private theorem label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply];exact (hp x).trans (ih _)

private theorem clocks (k : ℕ) : ∃ h : ℕ, k≤h ∧ 3^h≤2^k*2^h ∧ 2*(2^k*2^h)<3*3^h := by
  have ex : ∃ n : ℕ, 2^k*2^n<3^n := by
    refine ⟨2*k+1,?_⟩
    have ineq := Nat.pow_le_pow_left (show 8≤9 by decide) k
    rw [pow_succ, pow_succ, pow_mul, pow_mul]
    norm_num at *
    rw [←Nat.mul_assoc,←mul_pow 2 4 k]
    change 8^k*2<9^k*3
    have pos : 0<(9:ℕ)^k := by positivity
    omega
  let n := Nat.find ex
  have hit : 2^k*2^n<3^n := Nat.find_spec ex
  have kn : k<n := by
    by_contra! hn
    have hk : 2^n≤2^k := Nat.pow_le_pow_right (by decide) hn
    have small := Nat.mul_le_mul_right (2^n) hk
    rw [←mul_pow] at small
    change 4^n≤2^k*2^n at small
    exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left (show 3≤4 by decide) n).trans small)) hit
  obtain ⟨h,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  refine ⟨h,by omega,?_,?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min ex (show h<n by omega))
  · rw [hn,pow_succ,pow_succ] at hit
    nlinarith only [hit]

private theorem invertible {a m : ℕ} (cop : a.Coprime m) (large : 1 < m) (b : ℕ) :
    ∃ x, a*x ≡ b [MOD m] := by
  obtain ⟨x,_,xx⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop large
  have hx : a*x ≡ 1 [MOD m] := by
    change _%m=1%m
    rwa [Nat.mod_eq_of_lt large]
  exact ⟨x*b, by simpa only [←Nat.mul_assoc,one_mul] using hx.mul_right b⟩

private theorem compact_height {h k v : ℕ} (bal : 2*(2^k*2^h)<3*3^h)
    (bound : v<2^(k+1)*3^(2*h+10)) : 17^3*(2^h*v)^2≤3^(3*(2*h+10)) := by
  let D := 2*h+10
  have hA : 2^h*v < (3*3^h)*3^D := by
    have cap := Nat.mul_lt_mul_of_pos_left bound (show 0<2^h by positivity)
    rw [pow_succ 2 k] at cap
    nlinarith only [cap,Nat.mul_le_mul_right (3^D) bal.le]
  have square := Nat.pow_le_pow_left hA.le 2
  have num : 17^3*(3*3^h)^2≤3^D := by
    dsimp [D];rw [Nat.mul_comm 2 h,pow_add,pow_mul];nlinarith only [Nat.zero_le ((3^h)^2)]
  calc
    17^3*(2^h*v)^2 ≤ 17^3*((3*3^h)*3^D)^2 := Nat.mul_le_mul_left _ square
    _ = (17^3*(3*3^h)^2)*(3^D)^2 := by ring
    _ ≤ (3^D)*(3^D)^2 := Nat.mul_le_mul_right _ num
    _ = 3^(3*(2*h+10)) := by dsimp [D];rw [Nat.mul_comm 3 (2*h+10),pow_mul];ring

private theorem two_order (j : ℕ) : orderOf (2 : ZMod (3^(j+1)))=2*3^j := by
  have four : orderOf ((2 : ZMod (3^(j+1)))^2)=3^j := by
    convert ZMod.orderOf_one_add_prime (by decide : Nat.Prime 3) (by decide) j using 1
    congr 1
    norm_num
  let f := ZMod.castHom (show 3 ∣ 3^(j+1) from dvd_pow_self _ (by omega)) (ZMod 3)
  have sm : orderOf (2 : ZMod 3)=2 := by
    apply orderOf_eq_prime (p:=2) <;> decide
  have dv := orderOf_map_dvd f.toMonoidHom (2 : ZMod (3^(j+1)))
  change orderOf (f 2) ∣ orderOf (2 : ZMod (3^(j+1))) at dv
  rw [show f 2=2 by exact map_ofNat _ _,sm] at dv
  rw [orderOf_pow_of_dvd (by decide : 2≠0) dv] at four
  omega

private theorem root {b j : ℕ} (cop : b.Coprime (3^(j+1))) : ∃ u : ℕ, 2^u ≡ b [MOD 3^(j+1)] := by
  let x := ZMod.unitOfCoprime 2 (Nat.Coprime.pow_right (j+1) (by decide : Nat.Coprime 2 3))
  let y := ZMod.unitOfCoprime b cop
  have order : orderOf x=Nat.card (ZMod (3^(j+1)))ˣ := by
    rw [←orderOf_injective _ Units.coeHom_injective x,Units.coeHom_apply]
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
    change orderOf (2 : ZMod (3^(j+1)))=3^j*2
    rw [two_order,Nat.mul_comm]
  have gen : Subgroup.zpowers x=⊤ := by
    rw [←Subgroup.card_eq_iff_eq_top,Nat.card_zpowers];exact order
  have hy : y ∈ Submonoid.powers x := mem_powers_iff_mem_zpowers.mpr (gen ▸ Subgroup.mem_top y)
  obtain ⟨u,hu⟩ := hy
  have h := congrArg (fun e : (ZMod (3^(j+1)))ˣ => (e : ZMod (3^(j+1)))) hu
  change ((2 : ZMod (3^(j+1)))^u)=(b : ZMod (3^(j+1))) at h
  exact ⟨u,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h)⟩

private theorem choose_phase (j plus minus N : ℕ) (unit : plus%3 ≠ minus%3) :
    ∃ k : ℕ, N≤k ∧ 2^k+plus≡minus [MOD 3^(j+1)] := by
  let M:=3^(j+1)
  let r:=plus%M
  let t:=minus+M-r
  have pos : 0<M := by positivity
  have small : r<M := Nat.mod_lt _ pos
  have re : t+r=minus+M := by dsimp [t];omega
  have div : 3∣M := dvd_pow_self _ (by omega)
  have mc : M%3=0 := Nat.mod_eq_zero_of_dvd div
  have rr : r%3=plus%3 := Nat.mod_mod_of_dvd _ div
  have tc : t.Coprime (3^(j+1)) := by
    apply Nat.Coprime.pow_right
    apply ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2 _).symm
    clear * -mc rr re unit;omega
  obtain ⟨u,hu⟩:=root tc
  have co := Nat.Coprime.pow_right (j+1) (by decide : Nat.Coprime 2 3)
  have per := Nat.ModEq.pow_totient co
  let o:=Nat.totient M
  have op : 1≤o := Nat.totient_pos.mpr pos
  refine ⟨u+o*N,by have := Nat.mul_le_mul_right N op;omega,?_⟩
  have eq : 2^(u+o*N)≡t [MOD M] := by
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using hu.mul (per.pow N)
  have rm : plus≡r [MOD M] := by dsimp [r];change _=(_%_)%_;rw [Nat.mod_mod]
  have f := eq.add rm
  rw [re] at f
  exact f.trans (by change (minus+M)%M=minus%M;rw [Nat.add_mod_right])

private theorem realize_affine (h p k plus minus : ℕ) (ek : 0<k)
    (sp : plus<2^k) (sm : minus<2^k) (ev : Even plus) (od : Odd minus) :
    ∃ v y : ℕ, 0<v ∧ Odd v ∧ Odd y ∧
      2^h*v ≡ 17 [MOD 3^(2*h+10)] ∧ 3^(h+p)*v+plus=minus+2^k*y ∧
      v<2^(k+1)*3^(2*h+10) := by
  let D := 2*h+10
  let r := minus+2^k-plus
  have rr : r+plus=minus+2^k := by dsimp [r];omega
  have rlt : r<2^(k+1) := by rw [pow_succ];omega
  obtain ⟨b,hb⟩ := invertible (Nat.Coprime.pow (h+p) (k+1) (by decide : Nat.Coprime 3 2))
    (show 1 < 2^(k+1) from one_lt_pow₀ (by decide) (by omega)) r
  obtain ⟨c,hc⟩ := invertible (Nat.Coprime.pow h D (by decide : Nat.Coprime 2 3))
    (show 1 < 3^D from one_lt_pow₀ (by decide) (by dsimp [D];omega)) 17
  let cop := Nat.Coprime.pow (k+1) D (by decide : Nat.Coprime 2 3)
  let x := Nat.chineseRemainder cop b c
  let v := x.val
  have cv : 3^(h+p)*v≡r [MOD 2^(k+1)] := (x.property.1.mul_left _).trans hb
  have ca : 2^h*v≡17 [MOD 3^D] := (x.property.2.mul_left _).trans hc
  have bound : v<2^(k+1)*3^D := Nat.chineseRemainder_lt_mul cop b c (by positivity) (by positivity)
  let n := (3^(h+p)*v)/2^(k+1)
  have yy : 3^(h+p)*v+plus=minus+2^k*(2*n+1) := by
    have hx := Nat.div_add_mod (3^(h+p)*v) (2^(k+1))
    change 3^(h+p)*v % 2^(k+1)=r%2^(k+1) at cv
    rw [Nat.mod_eq_of_lt rlt] at cv
    change 2^(k+1)*n+_=3^(h+p)*v at hx
    rw [cv,pow_succ] at hx
    nlinarith only [hx,rr]
  have ov : Odd v := by
    have ew : Even (2^k) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
    have eqodd : Odd (3^(h+p)*v+plus) := yy ▸ od.add_even (ew.mul_right _)
    exact (Nat.odd_mul.mp ((Nat.odd_add.mp eqodd).mpr ev)).2
  exact ⟨v,2*n+1,by obtain ⟨l,hl⟩:=ov;omega,ov,⟨n,rfl⟩,ca,yy,bound⟩

private theorem reserve (p : ℕ) : 38*2^(3*p+12)*(3^p+1)≤3^(3*p+12) := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [show 3*(p+1)+12=3*p+12+3 by omega,pow_add 2 (3*p+12) 3,pow_add 3 (3*p+12) 3,pow_succ 3 p]
    nlinarith only [Nat.mul_le_mul_left 24 ih,Nat.zero_le (2^(3*p+12)), Nat.zero_le (3^(3*p+12))]

private theorem affine_family (L p plus minus : ℕ) (even : Even plus) (odd : Odd minus)
    (unit : plus%3≠minus%3) :
    ∃ i h v k y m t : ℕ, L≤h ∧ L≤k ∧ Odd v ∧ Odd y ∧
      17+243*i=2^h*v ∧ 3^(h+p)*v+plus=minus+2^k*y ∧
      (17+243*i) ≡ 17 [MOD 3^(2*h+10)] ∧ 17^3*(17+243*i)^2≤3^(3*(2*h+10)) ∧
      y+1=3^m*t ∧ 1<2^m*t ∧ 38*v<19+288*i ∧
      38*(2^m*t-1)<19+288*i ∧ 19+288*i≤38*y := by
  let m:=3*p+12
  obtain ⟨k,required,phase⟩:=choose_phase (3*p+11) plus minus (L+plus+minus+m+12) unit
  change 2^k+plus≡minus [MOD 3^m] at phase
  have lp : k<2^k := Nat.lt_two_pow_self
  have kl : L≤k := by dsimp [m] at required;omega
  have pc : plus<2^k := by omega
  have mc : minus<2^k := by omega
  obtain ⟨h,kh,lo,hi⟩:=clocks k
  have mh : m≤h := by omega
  have hh : 7≤h := by omega
  obtain ⟨v,y,vp,ov,oy,tr,eq,bs⟩:=realize_affine h p k plus minus (by omega) pc mc even odd
  have ca : (2^h*v)%243=17 := tr.of_dvd (show 3^5∣3^(2*h+10) by exact Nat.pow_dvd_pow _ (by omega))
  let i := (2^h*v)/243
  have aa : 17+243*i=2^h*v := by dsimp [i];omega
  have zero : 3^(h+p)*v≡0 [MOD 3^m] := Nat.modEq_zero_iff_dvd.mpr
    ((Nat.pow_dvd_pow 3 (show m≤h+p by omega)).trans (dvd_mul_right _ _))
  have eqmod : plus≡minus+2^k*y [MOD 3^m] := by
    rw [←eq];simpa only [zero_add] using (zero.add_right plus).symm
  have sy : 3^m∣y+1 := by
    have e : minus+2^k*(y+1)≡minus+0 [MOD 3^m] := by
      have vv := (eqmod.add_left (2^k)).symm.trans phase
      convert vv using 1;ring
    have dv := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ e)
    exact (Nat.Coprime.pow m k (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left dv
  obtain ⟨t,tt⟩:=sy
  rw [pow_add] at eq
  have ylo : y≤3^p*(2^h*v) := by
    have up := Nat.mul_le_mul_left (3^p) (Nat.mul_le_mul_right v lo)
    apply Nat.lt_succ_iff.mp
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    nlinarith only [up,pc,eq,Nat.zero_le minus]
  have yhi : 2^h*v≤3*y+3 := by
    have rev := Nat.mul_lt_mul_of_pos_right hi vp
    have big := Nat.le_mul_of_pos_right (3^h*v) (show 0<3^p by positivity)
    apply Nat.lt_succ_iff.mp
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    nlinarith only [rev,eq,mc,big,Nat.zero_le plus,Nat.zero_le (2^k*y)]
  have v64 := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (n:=2) (by decide) (show 6≤h by omega))
  have yp : 0<y := by clear * -oy;obtain ⟨l,hl⟩:=oy;omega
  have tp : 0<t := by by_contra! z;rw [Nat.eq_zero_of_le_zero z,mul_zero] at tt;omega
  have xp : 1<2^m*t := (show 2≤2^m from Nat.pow_le_pow_right (n:=2) (by decide)
    (show 1 ≤ m by dsimp [m];omega)).trans (Nat.le_mul_of_pos_right _ tp)
  have fee : 38*(2^m*t-1)<2^h*v := by
    let A := 2^h*v
    have ap : 0<A := by dsimp [A];positivity
    have yt : y+1≤(3^p+1)*A := by change y≤3^p*A at ylo; nlinarith only [ylo,ap]
    have lhs : 38*(2^m*t)≤A := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^p+1)
      have pr := Nat.mul_le_mul_right t (reserve p)
      dsimp only [m] at tt ⊢
      nlinarith only [yt,tt,pr]
    change 38*(2^m*t-1)<A
    omega
  refine ⟨i,h,v,k,y,m,t,kl.trans kh,kl,ov,oy,aa,by rwa [pow_add],?_,?_,tt,xp,
    ?_,?_,?_⟩
  · exact aa ▸ tr
  · exact aa ▸ compact_height hi bs
  · clear * -aa vp v64;omega
  · clear * -aa fee;omega
  · clear * -aa yp yhi;omega

open TriplingPostcrestGuard
set_option exponentiation.threshold 700
set_option maxRecDepth 4000

private theorem in_row {j : ℕ} (ha : 2^595 ∣ 17+243*j) (hc : (17+243*j) ≡ 17 [MOD 3^65]) :
    ∃ k, 19+288*j = row k := by
  have h₂ : (17+243*j) ≡ 945713232253315523750607598505247894996611785428461609441142860754538624434821486491295185752806835801298377151185453197664364001727797849361018540407775598334859750986311072450850930748899293102542184786165760 [MOD 2^595] :=
    ha.modEq_zero_nat.trans (by decide)
  have h₃ : (17+243*j) ≡ 945713232253315523750607598505247894996611785428461609441142860754538624434821486491295185752806835801298377151185453197664364001727797849361018540407775598334859750986311072450850930748899293102542184786165760 [MOD 3^65] :=
    hc.trans (by decide)
  have hq := (Nat.modEq_and_modEq_iff_modEq_mul (m:=2^595) (n:=3^65) (by decide)).mp ⟨h₂,h₃⟩
  change (17+243*j)%1335761669148613700283543144320978506153294643724883201259875145252892788584583052569886278599047765658553767204081148032510663571526832015236175964967393734569694132981377324353868206996978599659786565660442624=945713232253315523750607598505247894996611785428461609441142860754538624434821486491295185752806835801298377151185453197664364001727797849361018540407775598334859750986311072450850930748899293102542184786165760%1335761669148613700283543144320978506153294643724883201259875145252892788584583052569886278599047765658553767204081148032510663571526832015236175964967393734569694132981377324353868206996978599659786565660442624 at hq
  have eqn := Nat.mod_add_div (17+243*j) 1335761669148613700283543144320978506153294643724883201259875145252892788584583052569886278599047765658553767204081148032510663571526832015236175964967393734569694132981377324353868206996978599659786565660442624
  rw [hq] at eqn
  refine ⟨(17+243*j)/1335761669148613700283543144320978506153294643724883201259875145252892788584583052569886278599047765658553767204081148032510663571526832015236175964967393734569694132981377324353868206996978599659786565660442624,?_⟩
  unfold row
  clear * -eqn
  omega

open TriplingPostcrestParity LowerFirstVariableReturn

private theorem compare_visit {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ s, P s ↔ P (shortcutStep s)) (hw : TriplingRaisedWeightCompatible W)
    {i h v n b y x m : ℕ} (aa : 17+243*i=2^h*v)
    (tail : shortcutStep^[n] (3^h*v-1)=2^b*y) (rev : shortcutStep^[m] x=y)
    (xp : 0<x) (vfee : 38*v<19+288*i) (fee : 38*x<19+288*i)
    (below : TriplingAgreementBelowWith W P (19+288*i)) :
    P (19+288*i) ↔ P (9*(19+288*i)-1) := by
  have vp : 0<v := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at aa
  have bound := (extendedTriplingWeight_ge (19+288*i)).trans (hw.1 _)
  have pl := TriplingInitialInterval38.initial_interval hp hw below vp (vfee.trans_le bound)
  have pr := TriplingInitialInterval38.initial_interval hp hw below xp (fee.trans_le bound)
  have l₁ : shortcutStep^[5] (19+288*i)=17+243*i := by
    rw [show 19+288*i=19+2^5*(9*i) by ring,shortcutIterate_add_pow,
      show shortcutStep^[5] 19=17 by decide,show shortcutSlope 5 19=27 by decide];ring
  have l₂ : shortcutStep^[5] (9*(19+288*i)-1)=16+243*i := by
    rw [show 9*(19+288*i)-1=170+2^5*(81*i) by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 170=16 by decide,show shortcutSlope 5 170=3 by decide];ring
  have lf:=label hp 5 (19+288*i)
  rw [l₁,aa] at lf
  have lh:=label hp h (2^h*v)
  rw [halve] at lh
  have rf:=label hp 5 (9*(19+288*i)-1)
  rw [l₂,show 16+243*i=2^h*v-1 by omega] at rf
  have rh:=label hp h (2^h*v-1)
  rw [adaptive_odd_shift h v vp] at rh
  have rn:=label hp n (3^h*v-1)
  rw [tail] at rn
  have rr:=label hp b (2^b*y)
  rw [halve] at rr
  have rm:=label hp m x
  rw [rev] at rm
  exact (lf.trans (lh.trans pl)).trans (rf.trans (rh.trans (rn.trans
    (rr.trans (rm.symm.trans pr))))).symm

private theorem density_seed (L n z : ℕ) (hn : 0<n) (even : Even z) :
    ∃ i h v b y m x : ℕ, let A:=17+243*i; let B:=19+288*i; let q:=3^h*v-1
      L≤h ∧ L≤b ∧ Odd v ∧ A=2^h*v ∧ A≡17 [MOD 3^(2*h+10)] ∧
      17^3*A^2≤3^(3*(2*h+10)) ∧ q≡z [MOD 2^n] ∧ shortcutStep^[n] q=2^b*y ∧
      Odd y ∧ 0<x ∧ 38*x<B ∧ B≤38*y ∧ 2^m∣x+1 ∧ shortcutStep^[m] x=y ∧
      B%9=1 ∧ shallowAdaptiveTriplingWeight B=B ∧ ¬TriplingShallowAdaptiveCovered B ∧
      TriplingJointReturnRemaining B ∧
      (∀ j l d w c f t : ℕ, A=2^j*w → 3^j*w=c+1 → 3^d*t=2^l*c+1 →
          f+1=2^d*t → B≤38*f) ∧
      ∀ {P : ℕ → Prop} {W : ℕ → ℕ}, (∀ s, P s ↔ P (shortcutStep s)) →
        TriplingRaisedWeightCompatible W → TriplingAgreementBelowWith W P B →
        (P B ↔ P (9*B-1)) := by
  obtain ⟨p,sp,unit⟩:=slope_unit n z
  let plus:=2^n*(shortcutStep^[n] z)
  let minus:=3^p*(z+1)
  have ev : Even plus := (Even.pow_of_ne_zero (by decide : Even 2) (by omega : n≠0)).mul_right _
  have od : Odd minus := (Odd.pow (by decide : Odd 3) : Odd (3^p)).mul (even.add_odd (by decide : Odd 1))
  obtain ⟨i,h,v,k,y,m,t,hh,kk,ov,oy,aa,eq,tr,cap,org,xp,vfee,fee,raw⟩ :=
    affine_family (595+L+n+z) p plus minus ev od unit.symm
  have tx : 0<t := by by_contra! bad;rw [Nat.eq_zero_of_le_zero bad,mul_zero] at xp;omega
  have vp : 0<v := by clear * -ov;obtain ⟨s,e⟩:=ov;omega
  have h595 : 595≤h := by clear * -hh;omega
  have dy : 2^595∣17+243*i := aa ▸ (Nat.pow_dvd_pow 2 h595).trans (dvd_mul_right _ _)
  obtain ⟨r,mem⟩:=in_row dy (tr.of_dvd (Nat.pow_dvd_pow 3 (show 65≤2*h+10 by clear * -h595;omega)))
  have ql : z+1≤3^h*v :=
    (show z+1≤h by clear * -hh;omega).trans ((show h≤3^h from (Nat.lt_pow_self (by decide : 1<3)).le).trans (Nat.le_mul_of_pos_right _ vp))
  have orig : 3^p*(3^h*v)+2^n*(shortcutStep^[n] z)=3^p*(z+1)+2^k*y := by
    rw [show 3^p*(3^h*v)=3^(h+p)*v by rw [pow_add];ring];exact eq
  obtain ⟨res,tail⟩:=landing sp (show n≤k by clear * -kk;omega) ql orig
  have rev : shortcutStep^[m] (2^m*t-1)=y := by rw [adaptive_odd_shift _ _ tx,←org,Nat.add_sub_cancel]
  refine ⟨i,h,v,k-n,y,m,2^m*t-1,by clear * -hh;omega,by clear * -kk;omega,ov,aa,tr,cap,res,
    tail,oy,by clear * -xp;omega,fee,raw,⟨t,by clear * -xp;omega⟩,rev,by clear * -i;omega,mem ▸ light r,mem ▸ shallow r,mem ▸ remaining r,?_,?_⟩
  · intro j l d w c f s phys atcrest run src
    by_contra! cheap
    have large : 100≤17+243*i := aa ▸ (show 100≤2^7 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (show 7≤h by clear * -h595;omega)).trans (Nat.le_mul_of_pos_right _ vp))
    have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right 17 (243*i))).mp tr.symm
    have nr := native_reverse_necessary large (by ring : 27*(19+288*i)+31=32*(17+243*i))
      phys atcrest run src cheap dv
    exact (Nat.not_lt_of_ge cap) nr.2
  · intro P W hp hw below
    exact compare_visit hp hw aa tail rev (by clear * -xp;omega) vfee fee below

/-- Every finite postcrest parity word beginning with an even step occurs on
arbitrarily deep live lower-first parents. After the word, a halving run
reaches an odd site y. An affordable source x reaches y, while every native
single reverse-run visitor exceeds the original strict interval budget. -/
theorem compact_itinerary_return (tailWord : List Bool) (L : ℕ) :
    let w := false :: tailWord
    ∃ i h v b y m x : ℕ, let A:=17+243*i; let B:=19+288*i; let q:=3^h*v-1
      L≤h ∧ L≤b ∧ Odd v ∧ A=2^h*v ∧ A≡17 [MOD 3^(2*h+10)] ∧
      17^3*A^2≤3^(3*(2*h+10)) ∧
      (∀ j (hj : j<w.length), (shortcutStep^[j] q)%2=(w[j]'hj).toNat) ∧
      shortcutStep^[w.length] q=2^b*y ∧ Odd y ∧ 0<x ∧ 38*x<B ∧ B≤38*y ∧
      2^m∣x+1 ∧ shortcutStep^[m] x=y ∧ B%9=1 ∧ shallowAdaptiveTriplingWeight B=B ∧
      ¬TriplingShallowAdaptiveCovered B ∧ TriplingJointReturnRemaining B ∧
      (∀ j l d u c f t : ℕ, A=2^j*u → 3^j*u=c+1 → 3^d*t=2^l*c+1 →
          f+1=2^d*t → B≤38*f) ∧
      ∀ {P : ℕ → Prop} {W : ℕ → ℕ}, (∀ s, P s ↔ P (shortcutStep s)) →
        TriplingRaisedWeightCompatible W → TriplingAgreementBelowWith W P B →
        (P B ↔ P (9*B-1)) := by
  obtain ⟨z,hz,ez,_,equiv⟩:=even_word_seed tailWord
  obtain ⟨i,h,v,b,y,m,x,hl,bl,ov,aa,tr,cap,res,rest⟩:=
    density_seed L (tailWord.length+1) z (by omega) ez
  have modz : (3^h*v-1)%2^(tailWord.length+1)=z := Eq.trans res (Nat.mod_eq_of_lt hz)
  have wpath:= (follows_iff_getElem _ _).mp ((equiv _).mpr modz)
  exact ⟨i,h,v,b,y,m,x,hl,bl,ov,aa,tr,cap,wpath,rest⟩

#print axioms compact_itinerary_return

end CollatzConjecture.TriplingLowerFirstPostcrest
