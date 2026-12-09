import Collatz.Community.Routes.TriplingDescent
import Collatz.Community.Ledger.TriplingTiedOddWidthNine
import Collatz.Community.Ledger.TriplingTiedEvenWidthTwelve
import Collatz.Community.Ledger.TriplingTiedSixExit

namespace CollatzConjecture.TriplingTiedDepthZeroFrontier

open Routes.TriplingDescent

/-- The original-budget comparison at one tied width. Width six uses its remaining
deep minus-one cofactor. -/
def WidthStep (s : ℕ) : Prop :=
  ∀ t : ℕ, Odd t → (s = 6 → 2^40 ∣ 2+18*t) →
    let b := 3+2^s*t
    b%9 = 1 → ¬TriplingShallowAdaptiveCovered b → TriplingJointReturnRemaining b →
    TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
    (ReachesOne b ↔ ReachesOne (9*b-1))

/-- Five width steps suffice for the tied branch at depth zero. On the phase with
base one modulo four, admission gives the one-modulo-144 row of
`triplingAgreement_of_compatibleCoverage`. -/
theorem branchStep_of_widths (w5 : WidthStep 5) (w6 : WidthStep 6) (w7 : WidthStep 7)
    (w8 : WidthStep 8) (w10 : WidthStep 10) : Routes.TriplingDescent.BranchStep 1 0 := by
  intro b _ adm shallow rem br below
  unfold JointBranch at br
  obtain ⟨d,u,g,v,s,t,a,z,param,_,shape,ht,_,anchor,hz,order,depth⟩ := br
  have hd : d=0 := by rcases depth with h | h | h <;> omega
  subst d
  have bu : b=u := by simpa using param.base
  subst b
  have tied : g=a ∧ a<s := by rcases order with h | h | h <;> omega
  obtain ⟨w,hw⟩ := param.odd_u
  have parity : u%4=1 ∨ u%4=3 := by omega
  obtain ⟨y,hy⟩ := hz
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  rcases parity with r | r
  · have phase : triplingFiniteUpperPhase 0 u=2 := by simp [triplingFiniteUpperPhase,r]
    rw [phase,r] at anchor
    have divides : 2^a ∣ 8 := ⟨z, by norm_num at anchor; omega⟩
    have bound : a≤3 := by
      by_contra! h
      exact (by decide : ¬16∣8) ((Nat.pow_dvd_pow 2 h).trans divides)
    have ha : a=3 := by interval_cases a <;> norm_num at anchor <;> omega
    obtain ⟨n,hn⟩ : ∃ n, s=4+n := ⟨s-4,by omega⟩
    rw [r,hn,pow_add] at shape
    have h16 : u%16=1 := by
      rw [show (2:ℕ)^4*2^n*t=16*(2^n*t) by ring] at shape
      omega
    have h144 : u%144=1 := by omega
    exact triplingAgreement_of_compatibleCoverage shallowAdaptiveTriplingWeight_compatible
      hp adm (.inr (.inr (.inl h144))) below
  · have phase : triplingFiniteUpperPhase 0 u=3 := by simp [triplingFiniteUpperPhase,r]
    rw [phase,r] at anchor
    have divides : 2^a ∣ 80 := ⟨z, by norm_num at anchor; omega⟩
    have bound : a≤4 := by
      by_contra! h
      exact (by decide : ¬32∣80) ((Nat.pow_dvd_pow 2 h).trans divides)
    have ha : a=4 := by interval_cases a <;> norm_num at anchor <;> omega
    have s5 : 5 ≤ s := by omega
    rw [r] at shape
    rw [shape] at adm shallow rem below ⊢
    by_cases small : s≤8 ∨ s=10
    · obtain rfl|rfl|rfl|rfl|rfl : s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=10 := by omega
      · exact w5 t ht (by omega) adm shallow rem below
      · by_cases deep : 2^40 ∣ 2+18*t
        · exact w6 t ht (fun _ => deep) adm shallow rem below
        · apply TriplingTiedSixExit.agreement_of_not_minusOne hp t ht adm _ below
          simpa only [show 1+18*t+1=2+18*t by omega] using deep
      · exact w7 t ht (by omega) adm shallow rem below
      · exact w8 t ht (by omega) adm shallow rem below
      · exact w10 t ht (by omega) adm shallow rem below
    rcases Nat.even_or_odd s with even | odd
    · have large : 12 ≤ s := by obtain ⟨n,hn⟩ := even; omega
      exact TriplingTiedEvenWidthTwelve.agreement_of_even_width hp s t even large ht adm below
    · exact TriplingTiedOddWidthNine.agreement_of_odd_width hp s t odd (by omega) ht adm below

#print axioms branchStep_of_widths

end CollatzConjecture.TriplingTiedDepthZeroFrontier
