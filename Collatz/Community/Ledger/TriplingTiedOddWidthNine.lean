import Collatz.Community.Ledger.TriplingTiedOddWidthNineteen
import Collatz.Community.Ledger.TriplingTiedHalfParent
import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

/-! The half-parent supplies the comparison at the successor of the central return.
A second affordable gate and a width-nine ternary charge repair fund its two cases. -/
namespace CollatzConjecture.TriplingTiedOddWidthNine
open Function TriplingOriginalBudgetIntervalRoute
private theorem visit {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b h : ℕ} (hit : shortcutStep^[h] a=b) : P a ↔ P b := by
  subst b
  induction h generalizing a with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hp a).trans ih
private theorem widthNineCharge {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (ht : 0 < t) (depth : 8∣1+81*t) (minus : (2+256*t)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (3+512*t)) : P (2*(1+81*t)-1) ↔ P 1 := by
  have cert : checkBudgetRoute 54271 157464 3 38
    [0,3,0,3,0,0,0,3,3,5,1,1,2,1,2,2,1,2,0,0,3,5]=true := by decide +kernel
  have r3 : (2+256*t)%243=226 := by
    have hh := congrArg (·%243) minus
    rw [Nat.mod_mod_of_dvd _ (by decide : 243∣4782969)] at hh
    exact hh
  have mult : t%243=92 := by
    have hh : t + 3553 = 243*(187*((2+256*t)/243)+187-197*t) := by
      clear * -r3; omega
    clear * -hh; omega
  have r4 : t%4=3 := by clear * -depth;omega
  have eqn : 2*(1+81*t)-1=54271+157464*(t/972) := by clear * -mult r4;omega
  have cap : 3*(54271+157464*(t/972))≤3+512*t := by clear * -eqn ht;omega
  have rank := (extendedTriplingWeight_ge (3+512*t)).trans (hw.1 _)
  obtain ⟨y,hy,cost,lab⟩ := interval_route_sound_of_budget hp hw cert (t/972) (cap.trans rank) below
  rw [eqn]
  exact lab.trans (TriplingInitialInterval38.initial_interval hp hw below hy (cost.trans_le (cap.trans rank)))
/-- When eight divides the central return, its successor is paid by the comparison
at 1 + 3^j t and the ordinary donor 3^(j-1) t. -/
private theorem nextPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j t : ℕ) (hj : 3≤j) (short : j≤12) (ht : Odd t) (unit : ¬3∣t)
    (deep : 8∣1+3^(j+1)*t) (below : TriplingAgreementBelowWith W P (3+8*4^j*t)) :
    P ((1+3^(j+1)*t)+1) ↔ P 1 := by
  obtain ⟨r,hr⟩ : ∃ r,j=r+3 := ⟨j-3,by omega⟩
  subst j
  let p := 3^r*t
  let B := 3+8*4^(r+3)*t
  let K := 1+81*p
  let c := 1+27*p
  have kf : 1+3^(r+3+1)*t=K := by dsimp [K,p]; simp only [pow_add];ring
  rw [kf] at deep ⊢
  obtain ⟨m,hm⟩ := deep
  have cp : 3*c=K+2 := by dsimp [c,K];omega
  have pos : 0<p := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=r)) ht.pos
  have bin : c%8=6 := by omega
  have tern : c%27=1 := by dsimp [c];omega
  have notOne : c%4782969≠1 := by
    intro h
    have cd : c=1+3^(r+3)*t := by dsimp [c,p];rw [pow_add];ring
    rw [cd] at h
    have full : 3^14∣3^(r+3)*t := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 h)
    have less := (pow_dvd_pow (3:ℕ) (show r+3+1≤14 by omega)).trans full
    rw [pow_succ] at less
    exact unit (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0<3) _) less)
  have raw : extendedTriplingWeight c=c := by unfold extendedTriplingWeight;split_ifs <;>omega
  have light := hw.2.2 c raw (Or.inl (by omega)) (by omega)
  have cap : p≤4^r*t := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide) r)
  have form : B=3+512*(4^r*t) := by dsimp [B];rw [pow_add];ring
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have gate := below c (by dsimp [c];omega) (by omega)
    (light.trans_lt ((show c<B by dsimp [c];omega).trans_le rank))
  have donor := TriplingInitialInterval38.initial_interval hp hw below (n:=9*p) (by omega)
    ((show 38*(9*p)<B by omega).trans_le rank)
  have odd : Odd (9*p) := (by decide : Odd (9:ℕ)).mul (((by decide : Odd (3:ℕ)).pow).mul ht)
  have step : shortcutStep c=shortcutStep (9*p) := by
    obtain ⟨v,hv⟩ := odd
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega),shortcutStep,
      ite_eq_right (by rw [Nat.even_iff];omega)]
    dsimp [c];omega
  have paidC := (hp c).trans (step ▸ (hp (9*p)).symm.trans donor)
  have meet : shortcutStep^[3] (K+1)=shortcutStep^[3] (9*c-1) := by
    rw [show K+1=1+2^3*m by omega,show 9*c-1=5+2^3*(3*m) by omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,show shortcutStep^[3] 1=2 by decide,
      show shortcutStep^[3] 5=2 by decide,show shortcutSlope 3 1=9 by decide,
      show shortcutSlope 3 5=3 by decide];omega
  exact (visit hp (rfl : shortcutStep^[3] (K+1)=_)).trans
    ((meet ▸ (visit hp (rfl : shortcutStep^[3] (9*c-1)=_))).symm.trans (gate.symm.trans paidC))

private theorem nineEight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (ht : Odd t) (unit : ¬3∣t) (admitted : (3+512*t)%9=1) (depth : 8∣1+81*t)
    (below : TriplingAgreementBelowWith W P (3+512*t)) :
    P (3+512*t) ↔ P (9*(3+512*t)-1) := by
  obtain ⟨lo,up,turn⟩ := TriplingTiedDepthZeroOddTail.orbits 3 t (by decide)
  change shortcutStep^[9] (3+512*t)=1+81*t at lo
  change shortcutStep^[9] (9*(3+512*t)-1)=3*(1+81*t)-1 at up
  change shortcutStep (2*(1+81*t)-1)=3*(1+81*t)-1 at turn
  obtain ⟨m,hm⟩ := depth
  have mid := shortcutFork_halvings 3 m
  change shortcutStep^[3] (8*m)=m at mid
  rw [←hm] at mid
  have rank := (extendedTriplingWeight_ge (3+512*t)).trans (hw.1 _)
  have lower := (visit hp lo).trans ((visit hp mid).trans
    (TriplingInitialInterval38.initial_interval hp hw below (n:=m) (by omega)
      ((show 38*m<3+512*t by omega).trans_le rank)))
  suffices upper : P (3*(1+81*t)-1) ↔ P 1 from lower.trans (upper.symm.trans (visit hp up).symm)
  have dep : 8∣1+81*t := ⟨m,hm⟩
  by_cases minus : (2+256*t)%4782969=4782952
  · exact (visit hp (h:=1) turn).symm.trans (widthNineCharge hp hw t ht.pos dep minus below)
  · have nxt := nextPaid hp hw 3 t (by decide) (by decide) ht unit dep below
    exact (TriplingTiedHalfParent.regular hp hw 3 t (by decide) admitted minus below).symm.trans nxt

/-- Every admitted odd tied width from nine is paid at the original shallow-adaptive rank. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j t : ℕ) (hj : 3≤j) (ht : Odd t) (admitted : (3+8*4^j*t)%9=1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+8*4^j*t)) :
    P (3+8*4^j*t) ↔ P (9*(3+8*4^j*t)-1) := by
  have unit : ¬3∣t := by
    rintro ⟨q,hq⟩
    have hh := (Nat.mod_mod_of_dvd (3+8*4^j*t) (by decide : 3∣9)).symm
    rw [admitted] at hh
    rw [hq,show 3+8*4^j*(3*q)=3*(1+8*4^j*q) by ring,Nat.mul_mod_right] at hh
    contradiction
  by_cases large : 8≤j
  · exact TriplingTiedOddWidthNineteen.agreement hp j t large ht unit below
  have hw := shallowAdaptiveTriplingWeight_compatible
  by_cases deep : 128∣1+3^(j+1)*t
  · exact TriplingTiedHalfParent.agreement_of_next hp hw j t hj ht.pos admitted
      ((by decide : 64∣128).trans deep)
      (nextPaid hp hw j t hj (by omega) ht unit ((by decide : 8∣128).trans deep) below) below
  by_cases edge : (1+3^(j+1)*t)%1099511627776=1099511627768
  · by_cases four : 4≤j
    · apply TriplingTiedMinusEightBridge.agreement hp hw j t four ht.pos _ below
      apply Nat.dvd_of_mod_eq_zero
      generalize 1+3^(j+1)*t=k at edge ⊢;omega
    · obtain rfl : j=3 := by omega
      apply nineEight hp hw t ht unit admitted _ below
      change (1+81*t)%1099511627776=1099511627768 at edge
      omega
  exact TriplingTiedOddWidthNineteen.offMinusEight hp j t hj (by omega) ht unit deep edge below

theorem agreement_of_odd_width {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s t : ℕ) (hs : Odd s) (large : 9 ≤ s) (ht : Odd t) (admitted : (3+2^s*t)%9=1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+2^s*t)) :
    P (3+2^s*t) ↔ P (9*(3+2^s*t)-1) := by
  obtain ⟨r,hr⟩ := hs
  have shape : s=2*(r-1)+3 := by omega
  have powEq : (2:ℕ)^s=8*4^(r-1) := by rw [shape,pow_add,pow_mul];norm_num;ring
  rw [powEq] at admitted below ⊢
  exact agreement hp (r-1) t (by omega) ht admitted below

#print axioms agreement
#print axioms agreement_of_odd_width
end CollatzConjecture.TriplingTiedOddWidthNine
