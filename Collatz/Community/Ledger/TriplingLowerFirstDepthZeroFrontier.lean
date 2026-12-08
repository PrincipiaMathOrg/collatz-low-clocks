import Collatz.Community.Routes.TriplingDescent
import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.TriplingLowerFirstDepthZeroFrontier
open Function Routes.TriplingDescent

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {m x y : ℕ} (h : shortcutStep^[m] x=y) : P x ↔ P y := by
  subst y
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply]; exact (hp x).trans ih

private theorem stepLabel (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- The five-step parent arms and the two-step comparisons have the same endpoints. -/
theorem row_orbits (k : ℕ) :
    let B := 19+288*k
    let n := 7+108*k
    shortcutStep^[5] B = 17+243*k ∧ shortcutStep^[5] (9*B-1) = 16+243*k ∧
    shortcutStep^[2] n = 17+243*k ∧ shortcutStep^[2] (3*n) = 16+243*k := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [show 19+288*k=19+2^5*(9*k) by ring,shortcutIterate_add_pow,
      show shortcutStep^[5] 19=17 by decide,show shortcutSlope 5 19=27 by decide]; ring
  · rw [show 9*(19+288*k)-1=170+2^5*(81*k) by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 170=16 by decide,show shortcutSlope 5 170=3 by decide]; ring
  · rw [show 7+108*k=7+2^2*(27*k) by ring,shortcutIterate_add_pow,
      show shortcutStep^[2] 7=17 by decide,show shortcutSlope 2 7=9 by decide]; ring
  · rw [show 3*(7+108*k)=21+2^2*(81*k) by ring,shortcutIterate_add_pow,
      show shortcutStep^[2] 21=16 by decide,show shortcutSlope 2 21=3 by decide]; ring

private theorem compare (k : ℕ) :
    let B:=19+288*k
    let n:=7+108*k
    (ReachesOne B ↔ ReachesOne (9*B-1)) ↔ (ReachesOne n ↔ ReachesOne (3*n)) := by
  obtain ⟨a,b,c,d⟩ := row_orbits k
  have lower := (label stepLabel a).trans (label stepLabel c).symm
  have upper := (label stepLabel b).trans (label stepLabel d).symm
  exact ⟨fun h => lower.symm.trans (h.trans upper),fun h => lower.trans (h.trans upper.symm)⟩

/-- The single light-parent comparison at the original induction rank. -/
def RowStep : Prop :=
  ∀ k : ℕ, let B := 19+288*k
    let n := 7+108*k
    shallowAdaptiveTriplingWeight B = B → ¬TriplingShallowAdaptiveCovered B →
    TriplingJointReturnRemaining B →
    TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne B →
    (ReachesOne n ↔ ReachesOne (3*n))

private theorem weight_cases (b : ℕ) :
    shallowAdaptiveTriplingWeight b = b ∨ shallowAdaptiveTriplingWeight b = 1048576*b := by
  classical
  unfold shallowAdaptiveTriplingWeight deepAdaptiveTriplingWeight adaptiveTriplingWeight
    extendedTriplingWeight
  split_ifs <;> simp

private theorem charged (b : ℕ) (pos : 0<b) (price : shallowAdaptiveTriplingWeight b=1048576*b)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b) :
    ReachesOne b ↔ ReachesOne (9*b-1) := by
  have pay (x : ℕ) (h : 0<x) (fee : 38*x<1048576*b) :=
    TriplingInitialInterval38.initial_interval stepLabel shallowAdaptiveTriplingWeight_compatible below
      h (price ▸ fee)
  exact (pay b pos (by omega)).trans (pay (9*b-1) (by omega) (by omega)).symm

private theorem row_branch (k : ℕ) (rem : TriplingJointReturnRemaining (19+288*k)) :
    JointBranch 2 0 (19+288*k) := by
  obtain ⟨i,j,_,_,d,u,g,v,_,_,_,_,p,threshold,_⟩ := remaining_branch rem
  have d0 : d=0 := by
    have E := p.base
    cases d with
    | zero => rfl
    | succ e =>
      rw [pow_succ] at E
      have z : 2^e*2*u=2*(2^e*u) := by ring
      rw [z] at E; omega
  subst d
  have shape : 19+288*k=u := by simpa using p.base
  subst u
  have phase : triplingFiniteUpperPhase 0 (19+288*k)=3 := by
    change (if (3^0*(19+288*k))%4=1 then 0+2 else 0+3)=3
    simp only [pow_zero,one_mul,ite_eq_right (by omega : (19+288*k)%4≠1)]
  have upper := p.upper
  rw [phase] at upper
  obtain ⟨w,hw⟩ := p.odd_v
  have high : 4 < g := by
    by_contra! low
    interval_cases g <;> norm_num at upper <;> omega
  refine ⟨0,19+288*k,g,v,4,1+18*k,4,5,p,threshold,by omega,⟨9*k,by omega⟩,
    by decide,?_,by decide,.inr (.inr ⟨rfl,high,rfl⟩),.inl ⟨rfl,rfl⟩⟩
  rw [phase,show (19+288*k)%4=3 by omega]; decide

/-- The lower-first depth-zero branch holds exactly when its light-parent row does. -/
theorem branchStep_iff_row : Routes.TriplingDescent.BranchStep 2 0 ↔ RowStep := by
  constructor
  · intro branch k
    dsimp only
    intro _ shallow rem below
    exact (compare k).mp (branch _ (by omega) (by omega) shallow rem (row_branch k rem) below)
  intro row b pos adm shallow rem br below
  obtain ⟨d,u,g,v,s,t,a,z,p,_,shape,ht,_,anchor,hz,order,depth⟩ := br
  have hd : d=0 := by rcases depth with h|h|h <;> omega
  subst d
  have bu : b=u := by simpa using p.base
  subst b
  have sa : s=a := by rcases order with h|h|h <;> omega
  subst s
  obtain ⟨v0,hv0⟩ := p.odd_u
  obtain ⟨v1,hv1⟩ := hz
  obtain ⟨v2,hv2⟩ := ht
  rcases (show u%4=1 ∨ u%4=3 by omega) with r|r
  · have phase : triplingFiniteUpperPhase 0 u=2 := by
      change (if (3^0*u)%4=1 then 0+2 else 0+3)=_
      simp only [pow_zero,one_mul,r]
      decide
    rw [phase,r] at anchor
    have divides : 2^a ∣ 8 := ⟨z,by norm_num at anchor;omega⟩
    have bound : a≤3 := by
      by_contra! h
      exact (by decide : ¬16∣8) ((Nat.pow_dvd_pow 2 h).trans divides)
    have ha : a=3 := by interval_cases a <;> norm_num at anchor <;> omega
    rw [r,ha] at shape
    have hu : u%16=9 := by norm_num at shape;omega
    exact charged u pos (by simp [shallowAdaptiveTriplingWeight,hu]) below
  · have phase : triplingFiniteUpperPhase 0 u=3 := by
      change (if (3^0*u)%4=1 then 0+2 else 0+3)=_
      simp only [pow_zero,one_mul,r]
      decide
    rw [phase,r] at anchor
    have divides : 2^a ∣ 80 := ⟨z,by norm_num at anchor;omega⟩
    have bound : a≤4 := by
      by_contra! h
      exact (by decide : ¬32∣80) ((Nat.pow_dvd_pow 2 h).trans divides)
    have ha : a=4 := by interval_cases a <;> norm_num at anchor <;> omega
    rw [r,ha] at shape
    obtain ⟨k,hk⟩ : ∃ k, u=19+288*k := ⟨u/288,by norm_num at shape;omega⟩
    rcases weight_cases u with light|full
    · rw [hk] at light shallow rem below ⊢
      exact (compare k).mpr (row k light shallow rem below)
    · exact charged u pos full below

#print axioms row_orbits
#print axioms branchStep_iff_row
end CollatzConjecture.TriplingLowerFirstDepthZeroFrontier
