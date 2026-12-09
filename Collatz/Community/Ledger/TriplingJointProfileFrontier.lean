import Collatz.Community.Ledger.TriplingJointClock26Width150
import Collatz.Community.Ledger.TriplingPrunedClockCaps
import Collatz.Community.Ledger.TriplingSecondaryInterval240
import Collatz.Community.Ledger.TriplingSecondaryTailDispatch
import Collatz.Community.Routes.TriplingDescent

/-! Depth caps and secondary upper thresholds on one joint-return witness. -/
namespace CollatzConjecture.TriplingJointProfileFrontier
open TriplingPrunedClockBands TriplingSecondaryInterval
open Routes.TriplingDescent

private theorem secondary {v : ℕ} (ov : Odd v) :
    ∃ h w : ℕ, 3*v+1 = 2^(h+1)*w ∧ Odd w := by
  obtain ⟨j,rfl⟩ := ov
  obtain ⟨h,w,fac,odd⟩ := adaptive_exists_odd_part (3*j+2) (by omega)
  refine ⟨h,w,?_,odd⟩
  rw [pow_succ,show 2^h*2*w = 2*(2^h*w) by ring,←fac];ring

private theorem phase {d u : ℕ} :
    triplingFiniteUpperPhase d u = d+2+(triplingFiniteUpperPhase d u-(d+2)) ∧
    triplingFiniteUpperPhase d u-(d+2) < 2 := by
  unfold triplingFiniteUpperPhase
  split <;> constructor <;> omega

private theorem inv (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
  exact (shortcutReachesOne_step_iff n).symm

/-- The lower difference width, upper secondary width, and depth caps all
refer to the same physical factorization of the parent. -/
def OpenJoint (b : ℕ) : Prop :=
  ∃ d u g v s t a z h w : ℕ, TriplingFiniteUpperParameters b d u g v ∧
    2 ≤ g ∧ g < 26 ∧ u = u%4+2^s*t ∧ Odd t ∧ 2 ≤ s ∧ s < 150 ∧
    3^(triplingFiniteUpperPhase d u)*(u%4) = 1+2^a*z ∧ Odd z ∧
    ((g < a ∧ s = g) ∨ (g = a ∧ a < s) ∨ (a < g ∧ s = a)) ∧
    3*v+1 = 2^(h+1)*w ∧ Odd w ∧
    (22 ≤ g → depthCap g (triplingFiniteUpperPhase d u-d) < d) ∧
    (g ≤ 4 → h < (profile d (triplingFiniteUpperPhase d u-(d+2)) g).width)

/-- The original induction only needs the jointly restricted witnesses. -/
theorem collatz_of_open_joint {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (ge : ∀ b, shallowAdaptiveTriplingWeight b ≤ W b)
    (step : ∀ b, 0 < b → b%9 = 1 → ¬TriplingShallowAdaptiveCovered b → 
      TriplingJointReturnRemaining b → ¬TriplingSecondaryTailDispatch.Covered b → OpenJoint b → 
      TriplingAgreementBelowWith W ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  apply TriplingUpperCofactorClock.collatz_of_joint_clock_26_width_150 hw ge ?_ n hn
  intro b bp adm outside remaining witness below
  by_cases tail : TriplingSecondaryTailDispatch.Covered b
  · exact TriplingSecondaryTailDispatch.agreement inv hw adm tail below
  obtain ⟨d,u,g,v,s,t,a,z,pr,glo,ghi,lower,ot,slo,shi,ref,oz,ord⟩:=witness
  have ph := phase (d:=d) (u:=u)
  by_cases cap : 22 ≤ g → depthCap g (triplingFiniteUpperPhase d u-d) < d
  · obtain ⟨h,w,sec,ow⟩:=secondary pr.odd_v
    by_cases small : g ≤ 4 → h < (profile d (triplingFiniteUpperPhase d u-(d+2)) g).width
    · exact step b bp adm outside remaining tail
        ⟨d,u,g,v,s,t,a,z,h,w,pr,glo,ghi,lower,ot,slo,shi,ref,oz,ord,sec,ow,cap,small⟩ below
    · push Not at small
      have eqn := pr.upper
      conv_lhs at eqn => rw [ph.1]
      rw [pr.base] at below ⊢
      exact parent_at_secondary_width inv hw (by have := pr.depth_le;omega) ph.2 glo small.1
        eqn pr.odd_v ow.pos sec small.2 below
  · push Not at cap
    have p : triplingFiniteUpperPhase d u = d+2 ∨ triplingFiniteUpperPhase d u = d+3 := by
      unfold triplingFiniteUpperPhase;split <;> simp
    rw [pr.base] at below adm ⊢
    exact agreement_shallowAdaptive inv hw ge cap.1 (by omega) pr.depth_le pr.odd_v
      adm p cap.2 pr.upper below

open private small_reference from Collatz.Community.Ledger.TriplingSecondaryInterval240

/-- The unresolved secondary upper width on the owner's upper-first shallow
branch is below both 29 and the threshold of the actual row. -/
theorem upperFirst_shallow_of_short_secondary
    (step : ∀ b, 0 < b → b%9 = 1 → ¬TriplingShallowAdaptiveCovered b → 
      TriplingJointReturnRemaining b → JointBranch 0 1 b → ¬TriplingSecondaryTailDispatch.Covered b → 
      (∃ d u g v s t a z h w : ℕ, TriplingFiniteUpperParameters b d u g v ∧
        1 ≤ d ∧ d ≤ 4 ∧ u = u%4+2^s*t ∧ Odd t ∧ 2 ≤ s ∧
        3^(triplingFiniteUpperPhase d u)*(u%4) = 1+2^a*z ∧ Odd z ∧
        g < a ∧ s = g ∧ 3*v+1 = 2^(h+1)*w ∧ Odd w ∧ h < 29 ∧
        h < (profile d (triplingFiniteUpperPhase d u-(d+2)) g).width) → 
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b → 
      (ReachesOne b ↔ ReachesOne (9*b-1))) : BranchStep 0 1 := by
  intro b bp adm outside remaining branch below
  by_cases tail : TriplingSecondaryTailDispatch.Covered b
  · exact TriplingSecondaryTailDispatch.agreement inv shallowAdaptiveTriplingWeight_compatible adm tail below
  have witness:=branch
  obtain ⟨d,u,g,v,s,t,a,z,pr,_,lower,ot,slo,ref,oz,ord,band⟩ := witness
  have order : g < a ∧ s = g := by simpa using ord
  have hd : 1 ≤ d ∧ d ≤ 4 := by simpa using band
  obtain ⟨h,w,sec,ow⟩:=secondary pr.odd_v
  have ph:=phase (d:=d) (u:=u)
  have pe:=pr.upper
  conv_lhs at pe => rw [ph.1]
  have rf:=ref
  conv_lhs at rf => rw [ph.1]
  by_cases large : 29 ≤ h
  · rw [pr.base] at below ⊢
    exact parent_of_shallow_upper_first inv shallowAdaptiveTriplingWeight_compatible hd.1 hd.2 ph.2
      pr.halving_ge order.1 rf pe pr.odd_v ow.pos sec large below
  have smallG : g ≤ 4 := by
    by_contra! hg
    have bad:=small_reference ⟨d,by omega⟩ ⟨_,ph.2⟩ ⟨u%4,Nat.mod_lt _ (by decide)⟩ hd.1
    change (3^(d+2+(triplingFiniteUpperPhase d u-(d+2)))*(u%4))%64≠1 at bad
    have div : 64∣2^a*z := (Nat.pow_dvd_pow 2 (show 6 ≤ a by omega)).trans (dvd_mul_right _ _)
    rw [rf,Nat.add_mod,Nat.mod_eq_zero_of_dvd div] at bad
    exact bad (by decide)
  by_cases wide : (profile d (triplingFiniteUpperPhase d u-(d+2)) g).width ≤ h
  · rw [pr.base] at below ⊢
    exact parent_at_secondary_width inv shallowAdaptiveTriplingWeight_compatible (by omega) ph.2
      pr.halving_ge smallG pe pr.odd_v ow.pos sec wide below
  exact step b bp adm outside remaining branch tail
    ⟨d,u,g,v,s,t,a,z,h,w,pr,hd.1,hd.2,lower,ot,slo,ref,oz,order.1,order.2,sec,ow,by omega,by omega⟩ below

#print axioms collatz_of_open_joint
#print axioms upperFirst_shallow_of_short_secondary
end CollatzConjecture.TriplingJointProfileFrontier
