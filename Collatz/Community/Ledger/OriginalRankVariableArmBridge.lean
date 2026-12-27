import Collatz.Community.Ledger.OriginalTwoDonorVariableBridge
import Collatz.Community.Ledger.OriginalTwoDonorRaw303

namespace CollatzConjecture.OriginalRankVariableArmBridge

open Function
open OriginalSinglePairReduction (Invariant upper)
open OriginalParentReturnWords (Meet)
open OriginalTwoDonorVariableBridge (callback position upper_contact)
open TriplingNineStackedThree (rank weight tier)
open OriginalPositiveCenterTwoBlock (lower_route upper_route word_counts)
open TriplingPhysicalBitHorizonWords (itinerary)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction

set_option exponentiation.threshold 1024
set_option maxHeartbeats 800000

abbrev cap : ℕ := 351332391321952904864

def Arms (t B Y : ℕ) : Prop :=
  (Meet B Y ∧ Meet (upper B) (3^(4+t)*Y+1)) ∨
  (Meet B (3^(4+t)*Y+1) ∧ Meet (upper B) Y)

private theorem rank_cap (x : ℕ) : rank x ≤ cap*x := by
  have level : weight (tier x) ≤ weight 5 := by
    unfold tier
    split_ifs <;> decide
  unfold rank
  split
  · exact Nat.mul_le_mul_right _ (level.trans (by decide))
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)

private theorem power_floor {a s v : ℕ} (base : s≤(2:ℕ)^a) (vp : 0<v) :
    s≤2^a*v :=
  base.trans (Nat.le_mul_of_pos_right _ vp)

private theorem hfloor {h v : ℕ} (vp : 0<v) : 72≤(2:ℕ)^(132+3*h)*(3^12*v) :=
  power_floor ((by decide +kernel : 72≤(2:ℕ)^132).trans
    (Nat.pow_le_pow_right (by decide) (by omega))) (by positivity)

private theorem hdata {h v : ℕ} (vp : 0<v) : 0<callback h v ∧ callback h v%9=1 := by
  have floor := hfloor (h:=h) vp
  have hm : callback h v+71 = 2^(132+3*h)*(3^12*v) :=
    Nat.sub_add_cancel ((by decide : 71≤72).trans floor)
  have div : 9 ∣ callback h v+71 := hm ▸
    dvd_mul_of_dvd_right ((by decide : 9 ∣ (3:ℕ)^12).trans (dvd_mul_right _ v)) _
  exact ⟨Nat.sub_pos_of_lt ((by decide : 71<72).trans_le floor), by omega⟩

/-- The physical arms can meet the two normalized bridge endpoints in either
order. The lower return, upper contact and residual contact have independent
clocks, with no signed-run or binary condition on Y. -/
theorem close_of_prices {h t B Y v : ℕ} (arms : Arms t B Y) (vp : 0<v)
    (mass : 3^(144+3*h)*v=2^(27+2*t)*Y+1) (ad : (2^(144+3*h)*v-1)%9=1)
    (pU : rank (2^(144+3*h)*v-1)<rank B) (pH : rank (callback h v)<rank B)
    {P : ℕ → Prop} (hp : Invariant P) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (upper B) := by
  let n := 144+3*h
  let m := 27+2*t
  let U := 2^n*v-1
  let D := 3^(96+2*h)*v-1
  let H := callback h v
  have up : 0<U := Nat.sub_pos_of_lt
    (power_floor ((by decide +kernel : 2≤(2:ℕ)^144).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp only [n]; omega))) vp)
  obtain ⟨hpH, adH⟩ := hdata (h:=h) vp
  have lower : shortcutStep^[n+m] U=Y := by
    rw [← (word_counts n m).1]
    exact (itinerary (lower_route vp mass)).1
  have upperU : shortcutStep^[n] (upper U)=upper D := by
    have three : 3*(48+h)=n := by dsimp only [n]; omega
    have two : 2*(48+h)=96+2*h := by omega
    simpa only [three, two, U, D] using upper_route (48+h) v vp
  have upperH : shortcutStep^[132+3*h] (upper H)=upper D := upper_contact (h:=h) vp
  have lowerH : shortcutStep^[(132+3*h)+m] H=3^(4+t)*Y+1 := position (h:=h) (t:=t) vp mass
  have link : P Y ↔ P (3^(4+t)*Y+1) := calc
    P Y ↔ P U := of_meet hp ⟨0,n+m,lower.symm⟩
    _ ↔ P (upper U) := below U up ad pU
    _ ↔ P (upper D) := of_meet hp ⟨n,0,upperU⟩
    _ ↔ P (upper H) := of_meet hp ⟨0,132+3*h,upperH.symm⟩
    _ ↔ P H := (below H hpH adH pH).symm
    _ ↔ P (3^(4+t)*Y+1) := of_meet hp ⟨(132+3*h)+m,0,lowerH⟩
  rcases arms with ⟨l,r⟩ | ⟨l,r⟩
  · exact (of_meet hp l).trans (link.trans (of_meet hp r).symm)
  · exact (of_meet hp l).trans (link.symm.trans (of_meet hp r).symm)

private theorem shifted_price {M N L c d v Y intercept : ℕ} (coefficient : M*c*L≤N)
    (gap : intercept<M*c*d) (floor : d≤L*v) (mass : N*v=M*Y+intercept) :
    c*(L*v-d)<Y := by
  have scale : M*c*(L*v)≤M*Y+intercept := calc
    _ = (M*c*L)*v := by ac_rfl
    _ ≤ N*v := Nat.mul_le_mul_right _ coefficient
    _ = _ := mass
  have parts : M*c*(L*v-d)+M*c*d=M*c*(L*v) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel floor]
  apply Nat.lt_of_mul_lt_mul_left (a:=M)
  rw [← Nat.mul_assoc]
  omega

/-- One fixed coefficient inequality pays both donors whenever the
normalized terminal value is at most s times the caller's rank. -/
theorem price_of_coefficient {h t s Y v : ℕ} (sp : 0<s) (vp : 0<v)
    (mass : 3^(144+3*h)*v=2^(27+2*t)*Y+1)
    (coeff : 2^(27+2*t)*(s*cap)*(2^(132+3*h)*3^12)≤3^(144+3*h)) :
    s*rank (2^(144+3*h)*v-1)<Y ∧ s*rank (callback h v)<Y := by
  let M := 2^(27+2*t)
  let C := s*cap
  have lo_le_hi : (2:ℕ)^(144+3*h)≤2^(132+3*h)*3^12 := calc
    _ = 2^(132+3*h)*2^12 := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)
  have largeM : 1<M :=
    (by decide : 1<(2:ℕ)^27).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have posC : 0<C := Nat.mul_pos sp (by decide)
  have gap : 1<M*C := largeM.trans_le (Nat.le_mul_of_pos_right _ posC)
  have gapH : 1<M*C*71 := gap.trans_le (Nat.le_mul_of_pos_right _ (by decide))
  have lu : 1≤(2:ℕ)^(144+3*h)*v :=
    power_floor (Nat.succ_le_of_lt (by positivity)) vp
  have lh : 71≤(2^(132+3*h)*3^12)*v := by
    rw [Nat.mul_assoc]
    exact (by decide : 71≤72).trans (hfloor vp)
  have pU : C*(2^(144+3*h)*v-1)<Y :=
    shifted_price ((Nat.mul_le_mul_left (M*C) lo_le_hi).trans coeff)
      (by simpa only [Nat.mul_one] using gap) lu mass
  have pH : C*callback h v<Y := by
    unfold callback
    rw [← Nat.mul_assoc (2^(132+3*h)) (3^12) v]
    exact shifted_price coeff gapH lh mass
  exact ⟨(Nat.mul_le_mul_left s (rank_cap _)).trans_lt (by rw [← Nat.mul_assoc]; exact pU),
    (Nat.mul_le_mul_left s (rank_cap _)).trans_lt (by rw [← Nat.mul_assoc]; exact pH)⟩

theorem close_of_coefficient {h t s B Y v : ℕ} (arms : Arms t B Y) (sp : 0<s) (vp : 0<v)
    (mass : 3^(144+3*h)*v=2^(27+2*t)*Y+1) (ad : (2^(144+3*h)*v-1)%9=1)
    (coeff : 2^(27+2*t)*(s*cap)*(2^(132+3*h)*3^12)≤3^(144+3*h))
    (budget : Y ≤ s * rank B)
    {P : ℕ → Prop} (hp : Invariant P) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (upper B) := by
  obtain ⟨pU,pH⟩ := price_of_coefficient sp vp mass coeff
  exact close_of_prices arms vp mass ad
    (Nat.lt_of_mul_lt_mul_left (pU.trans_le budget))
    (Nat.lt_of_mul_lt_mul_left (pH.trans_le budget)) hp below

private theorem grow_coefficient {c d a b j : ℕ} (base : c*2^a≤d*3^b) :
    c*2^(a+j)≤d*3^(b+j) := calc
  _ = (c*2^a)*2^j := by rw [pow_add, Nat.mul_assoc]
  _ ≤ (d*3^b)*3^j := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide) _)
  _ = _ := by rw [pow_add, Nat.mul_assoc]

/-- Increasing the donor height preserves the separate clock-27 price
coefficients. The depth of the actual donor can therefore depend on input. -/
theorem clock27_coefficients (h : ℕ) (height : 11≤h) :
    2^27*(312*cap)*2^(144+3*h)≤3^(144+3*h) ∧
    2^27*(12*cap)*(2^(132+3*h)*3^12)≤5*3^(144+3*h) := by
  let j := 3*(h-11)
  have hn : 144+3*h=177+j := by dsimp only [j]; omega
  have hh : 132+3*h=165+j := by dsimp only [j]; omega
  rw [hn, hh]
  constructor
  · simpa only [one_mul] using
      (grow_coefficient (c:=2^27*(312*cap)) (d:=1) (a:=177) (b:=177) (j:=j)
        (by decide +kernel))
  · calc
      _ = (2^27*(12*cap)*3^12)*2^(165+j) := by
        rw [Nat.mul_comm (2^(165+j)) (3^12), ← Nat.mul_assoc]
      _ ≤ _ := grow_coefficient (a:=165) (b:=177) (j:=j) (by decide +kernel)

theorem clock27_prices {h Y v : ℕ} (height : 11≤h) (vp : 0<v)
    (mass : 3^(144+3*h)*v=2^27*Y+1) :
    312*rank (2^(144+3*h)*v-1)<Y ∧ 12*rank (callback h v)<5*Y := by
  obtain ⟨cU,cH⟩ := clock27_coefficients h height
  have lu : 1≤(2:ℕ)^(144+3*h)*v :=
    power_floor (Nat.succ_le_of_lt (by positivity)) vp
  have lh : 71≤(2^(132+3*h)*3^12)*v := by
    rw [Nat.mul_assoc]
    exact (by decide : 71≤72).trans (hfloor vp)
  have mass5 : (5*3^(144+3*h))*v=2^27*(5*Y)+5 := by
    rw [Nat.mul_assoc, mass, Nat.mul_add, Nat.mul_one]
    ac_rfl
  have lo : (312*cap)*(2^(144+3*h)*v-1)<Y :=
    shifted_price cU (by decide +kernel) lu mass
  have hi : (12*cap)*callback h v<5*Y := by
    unfold callback
    rw [← Nat.mul_assoc (2^(132+3*h)) (3^12) v]
    exact shifted_price cH (by decide +kernel) lh mass5
  exact ⟨(Nat.mul_le_mul_left 312 (rank_cap _)).trans_lt (by rw [← Nat.mul_assoc]; exact lo),
    (Nat.mul_le_mul_left 12 (rank_cap _)).trans_lt (by rw [← Nat.mul_assoc]; exact hi)⟩

private theorem fit_clock27 {u d Y B : ℕ} (lo : 312*u<Y) (hi : 12*d<5*Y)
    (budget : 5*Y≤12*B) : u<B ∧ d<B := by omega

theorem close_clock27_of_budget {h B Y v : ℕ} (arms : Arms 0 B Y) (height : 11≤h) (vp : 0<v)
    (mass : 3^(144+3*h)*v=2^27*Y+1) (ad : (2^(144+3*h)*v-1)%9=1)
    (budget : 5*Y≤12*rank B)
    {P : ℕ → Prop} (hp : Invariant P) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (upper B) := by
  obtain ⟨lo, hi⟩ := clock27_prices height vp mass
  obtain ⟨pU, pH⟩ := fit_clock27 lo hi budget
  exact close_of_prices arms vp mass ad pU pH hp below

/-- The 33-halving bridge at donor height 62 pays whenever the normalized
lower endpoint is at most the caller's rank. -/
theorem close_clock33_height62 {B Y v : ℕ} (arms : Arms 3 B Y) (vp : 0<v)
    (mass : 3^186*v=2^33*Y+1) (ad : (2^186*v-1)%9=1) (budget : Y≤rank B)
    {P : ℕ → Prop} (hp : Invariant P) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (upper B) :=
  close_of_coefficient (h:=14) (s:=1) arms (by decide) vp mass ad
    (by decide +kernel) (by simpa only [one_mul] using budget) hp below

/-- One more unit of donor height permits a normalized endpoint up to four
times the caller's rank, with the same 33-halving clock. -/
theorem close_clock33_height63 {B Y v : ℕ} (arms : Arms 3 B Y) (vp : 0<v)
    (mass : 3^189*v=2^33*Y+1) (ad : (2^189*v-1)%9=1) (budget : Y≤4*rank B)
    {P : ℕ → Prop} (hp : Invariant P) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (upper B) :=
  close_of_coefficient (h:=15) (s:=4) arms (by decide) vp mass ad
    (by decide +kernel) budget hp below

#print axioms close_of_prices
#print axioms price_of_coefficient
#print axioms close_of_coefficient
#print axioms close_clock27_of_budget
#print axioms close_clock33_height62
#print axioms close_clock33_height63

end CollatzConjecture.OriginalRankVariableArmBridge
