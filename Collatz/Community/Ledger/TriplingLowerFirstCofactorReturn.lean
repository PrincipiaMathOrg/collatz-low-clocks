import Collatz.Community.Ledger.TriplingLowerFirstCommonGap

namespace CollatzConjecture.TriplingLowerFirstCofactorReturn

open Function
open private reduce_exception from Collatz.Community.Ledger.TriplingLowerFirstWidthFourResidual
set_option maxHeartbeats 1500000

/-- The prefix length, odd count and numerator of its rational zero reference. -/
inductive ZeroPrefix : ℕ → ℕ → ℕ → Prop
  | empty : ZeroPrefix 0 0 5
  | evenOdd : ZeroPrefix 2 1 13
  | odd : ZeroPrefix 1 1 14
  | oddEvenOdd : ZeroPrefix 3 2 38
  | fourOdd : ZeroPrefix 4 4 340
  | threeOdd : ZeroPrefix 3 3 116

private theorem prefixVisit {p b a Z y : ℕ} (row : ZeroPrefix p b a)
    (hz : 5≤Z) (line : 3^b*Z=a+2^p*y) : shortcutStep^[p] (Z-5)=y := by
  cases row
  · norm_num at line
    have decomp : Z-5=0+2^0*((Z-5)/1) := by omega
    conv_lhs => rw [decomp, shortcutIterate_add_pow]
    rw [show shortcutStep^[0] 0=0 by decide, show shortcutSlope 0 0=1 by decide]
    omega
  · norm_num at line
    have decomp : Z-5=2+2^2*((Z-5)/4) := by omega
    conv_lhs => rw [decomp, shortcutIterate_add_pow]
    rw [show shortcutStep^[2] 2=2 by decide, show shortcutSlope 2 2=3 by decide]
    omega
  · norm_num at line
    have decomp : Z-5=1+2^1*((Z-5)/2) := by omega
    conv_lhs => rw [decomp, shortcutIterate_add_pow]
    rw [show shortcutStep^[1] 1=2 by decide, show shortcutSlope 1 1=3 by decide]
    omega
  · norm_num at line
    have decomp : Z-5=1+2^3*((Z-5)/8) := by omega
    conv_lhs => rw [decomp, shortcutIterate_add_pow]
    rw [show shortcutStep^[3] 1=2 by decide, show shortcutSlope 3 1=9 by decide]
    omega
  · norm_num at line
    have decomp : Z-5=15+2^4*((Z-5)/16) := by omega
    conv_lhs => rw [decomp, shortcutIterate_add_pow]
    rw [show shortcutStep^[4] 15=80 by decide, show shortcutSlope 4 15=81 by decide]
    omega
  · norm_num at line
    have decomp : Z-5=7+2^3*((Z-5)/8) := by omega
    conv_lhs => rw [decomp, shortcutIterate_add_pow]
    rw [show shortcutStep^[3] 7=26 by decide, show shortcutSlope 3 7=27 by decide]
    omega

private theorem stable {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact (hp x).trans (ih _)

private theorem halve (n x : ℕ) : shortcutStep^[n] (2^n*x)=x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply,pow_succ,show 2^n*2*x=2*(2^n*x) by ring,shortcutStep,
      ite_eq_left (show Even (2*(2^n*x)) from ⟨2^n*x,by omega⟩)]
    simpa using ih

private theorem physical {C : ℕ} (h : C%387420489=309860722) :
    C=1+729*(C/729) ∧ (2048*C-509)/81=19+18432*(C/729) ∧
      C%729=1 ∧ 2048*C=81*((2048*C-509)/81)+509 := by
  have hc:=Nat.mod_add_div C 387420489
  rw [h] at hc
  omega

private theorem returnedTrit {j b p n a u C' : ℕ} (hj : 7≤j)
    (line : 3^b*(3^(2*j+5)*u)+5*2^(p+n)=a+24*2^(p+n)*C')
    (phase : a+24*2^(p+n)*309860722 ≡ 5*2^(p+n) [MOD 1162261467]) :
    C'%387420489=309860722 := by
  have dvd : 1162261467 ∣ 3^b*(3^(2*j+5)*u) := by
    have t : 3^19 ∣ 3^(2*j+5) := Nat.pow_dvd_pow 3 (by omega)
    exact (t.trans (dvd_mul_right _ u)).trans (dvd_mul_left _ _)
  have e : a+24*2^(p+n)*C' ≡ 5*2^(p+n) [MOD 1162261467] := by
    rw [←line]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr dvd).add_right (5*2^(p+n))
  have f := Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) (e.trans phase.symm)
  have factor (x : ℕ) : 2^(p+n+3)*(3*x)=24*2^(p+n)*x := by
    rw [pow_add (2:ℕ) (p+n) 3];ring
  have f' : 2^(p+n+3)*(3*C') ≡ 2^(p+n+3)*(3*309860722) [MOD 1162261467] := by
    rw [factor,factor];exact f
  have hcop : Nat.Coprime 1162261467 (2^(p+n+3)) :=
    Nat.Coprime.pow_right _ (by decide : Nat.Coprime 1162261467 2)
  have cancel : 3*C' ≡ 3*309860722 [MOD 1162261467] := Nat.ModEq.cancel_left_of_coprime hcop f'
  have ret : C' ≡ 309860722 [MOD 387420489] :=
    Nat.ModEq.mul_left_cancel' (c:=3) (by decide) cancel
  exact ret

private theorem strictReturn {j b p n a u C C' : ℕ} (cu : C=8^(j+1)*u) (up : 0<u)
    (line : 3^b*(3^(2*j+5)*u)+5*2^(p+n)=a+24*2^(p+n)*C')
    (slope : 2*(3^b*3^(2*j+5))≤24*2^(p+n)*8^(j+1)) : C'<C := by
  have cp : 0<C := cu ▸ Nat.mul_pos (by positivity) up
  have ep : 0<2^(p+n) := by positivity
  have scale := Nat.mul_le_mul_right u slope
  rw [show 2*(3^b*3^(2*j+5))*u=2*(3^b*(3^(2*j+5)*u)) by ring,
    show 24*2^(p+n)*8^(j+1)*u=24*2^(p+n)*C by rw [cu];ring] at scale
  by_contra! no
  have low:=Nat.mul_le_mul_left (24*2^(p+n)) no
  have one:=Nat.mul_le_mul_left (2^(p+n)) (show 1≤C from cp)
  nlinarith only [low,scale,line,one,ep,Nat.zero_le a]

private theorem nearPaid {P : ℕ → Prop} {C C' : ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (ct : C%387420489=309860722) (ct' : C'%387420489=309860722)
    (dc : 1099511627776∣C) (dc' : 1099511627776∣C') (sm : C'<C)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P ((2048*C-509)/81)) :
    shallowAdaptiveTriplingWeight ((2048*C'-509)/81)<shallowAdaptiveTriplingWeight ((2048*C-509)/81) ∧
    (P (9*C'-1) ↔ P 1) := by
  obtain ⟨c,bc,_,_⟩:=physical ct
  obtain ⟨c',bc',_,_⟩:=physical ct'
  have w:=(E4HardRemaining.actual C dc ct).2.2
  have w':=(E4HardRemaining.actual C' dc' ct').2.2
  have lt : shallowAdaptiveTriplingWeight ((2048*C'-509)/81)<shallowAdaptiveTriplingWeight ((2048*C-509)/81) := by
    rw [w,w',bc,bc'];clear * -c c' sm;omega
  have sub : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P ((2048*C'-509)/81) :=
    fun i pos trit price => below i pos trit (price.trans lt)
  have edge:=below ((2048*C'-509)/81) (by rw [bc'];positivity) (by rw [bc'];clear * -C';omega) lt
  rw [bc'] at sub edge
  have dv : 1099511627776∣1+729*(C'/729) := c' ▸ dc'
  have result := (reduce_exception hp (C'/729) dv sub).mp edge
  rw [←c'] at result
  exact ⟨lt,result⟩

/-- A binary-aligned reset returns to a strictly cheaper physical parent at the
same height. The clock residue implies the full ternary admission of that parent. -/
theorem smaller_parent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {j r v v' p b a n : ℕ} (hj : 7≤j) (height : 40≤3*(j+1)+r)
    (vp : 0<v) (vp' : 0<v') (row : ZeroPrefix p b a)
    (trit : (8^(j+1)*(2^r*v))%387420489=309860722)
    (line : 3^b*(3^(2*j+5)*(2^r*v))+5*2^(p+n)=a+24*2^(p+n)*(8^(j+1)*(2^r*v')))
    (phase : a+24*2^(p+n)*309860722 ≡ 5*2^(p+n) [MOD 1162261467])
    (slope : 2*(3^b*3^(2*j+5))≤24*2^(p+n)*8^(j+1))
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P
      ((2048*(8^(j+1)*(2^r*v))-509)/81)) :
    let C:=8^(j+1)*(2^r*v)
    let C':=8^(j+1)*(2^r*v')
    (C'%387420489=309860722) ∧ v'<v ∧
    shallowAdaptiveTriplingWeight ((2048*C'-509)/81)<shallowAdaptiveTriplingWeight ((2048*C-509)/81) ∧
    (P (9*C-1) ↔ P 1) := by
  let u:=2^r*v
  let u':=2^r*v'
  let C:=8^(j+1)*u
  let C':=8^(j+1)*u'
  let Z:=3^(2*j+5)*u
  let Z':=3^(2*j+5)*u'
  change C'%387420489=309860722 ∧ v'<v ∧ _ ∧ (P (9*C-1) ↔ P 1)
  change C%387420489=309860722 at trit
  change 3^b*Z+5*2^(p+n)=a+24*2^(p+n)*C' at line
  have t':C'%387420489=309860722 := returnedTrit (u:=u) hj line phase
  have up : 0<u := by dsimp [u]; positivity
  have up' : 0<u' := by dsimp [u']; positivity
  have sm : C'<C := strictReturn (u:=u) rfl up line slope
  have smv : v'<v := by
    dsimp [C,C',u,u'] at sm
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left sm)
  have deep (w : ℕ) : 1099511627776∣8^(j+1)*(2^r*w) := by
    have e : 8^(j+1)*(2^r*w)=2^(3*(j+1)+r)*w := by rw [pow_add (2:ℕ),pow_mul];ring
    rw [e]
    exact (Nat.pow_dvd_pow 2 height).trans (dvd_mul_right _ w)
  obtain ⟨rank,smallPaid⟩:=nearPaid hp trit t' (deep v) (deep v') sm below
  have sub : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P ((2048*C'-509)/81) :=
    fun i pos trit price => below i pos trit (price.trans rank)
  have cur:=TriplingLowerFirstCommonGap.transfer hp shallowAdaptiveTriplingWeight_compatible
    (physical trit).2.2.1 (physical trit).2.2.2 (show C=8^(j+1)*u from rfl) (by clear * -hj;omega) up below
  have prev:=TriplingLowerFirstCommonGap.transfer hp shallowAdaptiveTriplingWeight_compatible
    (physical t').2.2.1 (physical t').2.2.2 (show C'=8^(j+1)*u' from rfl) (by clear * -hj;omega) up' sub
  have prevZ : P (Z'-5) ↔ P 1 := (prev.2.mp smallPaid).trans prev.1
  have cp' : 0<C' := by dsimp [C']; positivity
  have bigZ : 5≤Z := by
    dsimp [Z]
    have pow:=Nat.pow_le_pow_right (by decide : 0<3) (show 2≤2*j+5 by clear * -j;omega)
    have mul:=Nat.le_mul_of_pos_right (3^(2*j+5)) up
    clear * -pow mul;omega
  have post : 3^b*Z=a+2^p*(2^n*(24*C'-5)) := by
    have rem : 24*C'-5+5=24*C' := by clear * -cp';omega
    have sc:=congrArg (fun x : ℕ => 2^(p+n)*x) rem
    rw [pow_add (2:ℕ) p n] at sc line
    nlinarith only [sc,line]
  have pre:=prefixVisit row bigZ post
  have lap:=shortcut_signedFive_periods_of_positive (n:=j+2) (m:=3*u') (by positivity) (by positivity)
  have k0 : 2^(3*(j+2))*(3*u')=24*C' := by
    dsimp [C'];rw [pow_mul,show j+2=(j+1)+1 by rfl,pow_succ];ring
  have k1 : 3^(2*(j+2))*(3*u')=Z' := by
    dsimp [Z'];rw [show 2*j+5=2*(j+2)+1 by ring,pow_succ];ring
  rw [k0,k1] at lap
  have first:=stable hp p (Z-5)
  have second:=stable hp n (2^n*(24*C'-5))
  have last:=stable hp (3*(j+2)) (24*C'-5)
  rw [pre] at first
  rw [halve] at second
  rw [lap] at last
  exact ⟨t',smv,rank,cur.2.mpr ((first.trans (second.trans (last.trans prevZ))).trans cur.1.symm)⟩

#print axioms smaller_parent
end CollatzConjecture.TriplingLowerFirstCofactorReturn
