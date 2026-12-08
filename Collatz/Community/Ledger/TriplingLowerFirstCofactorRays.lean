import Collatz.Community.Ledger.TriplingLowerFirstCofactorReturn

namespace CollatzConjecture.TriplingLowerFirstCofactorRays

open TriplingLowerFirstCofactorReturn
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

/-- Parameters of the signed zero prefix and the returning clock, in height order. -/
structure Chart where
  steps : ℕ
  odds : ℕ
  numerator : ℕ
  sign : ℕ
  clock : ℕ
deriving DecidableEq

private def atResidue : ℕ → Chart
  | 0 => ⟨0,0,5,3,241650326⟩
  | 1 => ⟨3,2,38,1,531784357⟩
  | 2 => ⟨4,4,340,3,91305771⟩
  | 3 => ⟨2,1,13,1,218862093⟩
  | 4 => ⟨1,1,14,3,498683461⟩
  | _ => ⟨3,3,116,1,93558525⟩

def chart (h : ℕ) : Chart := atResidue (h%6)

private theorem periodic {x m period : ℕ} (hit : x^period ≡ 1 [MOD m]) (n : ℕ) :
    x^n ≡ x^(n%period) [MOD m] := by
  have h:=hit.pow (n/period)
  rw [one_pow,←pow_mul] at h
  have step:=h.mul_left (x^(n%period))
  rwa [←pow_add,Nat.mod_add_div,mul_one] at step

private theorem chartFacts (h : ℕ) :
    let f:=chart h
    ZeroPrefix f.steps f.odds f.numerator ∧ 8≤f.clock ∧ f.sign%2=1 ∧
    (3^(h%2)*f.sign)%4=3 ∧
    2^(h%3)*(3^f.odds*3*f.sign) ≡ f.numerator [MOD 2^(h%3)*4] ∧
    (f.numerator+24*Nat.powMod 2 (f.steps+f.clock) 1162261467*309860722)%1162261467 =
      (5*Nat.powMod 2 (f.steps+f.clock) 1162261467)%1162261467 := by
  have e₂ : h%2=(h%6)%2 := by omega
  have e₃ : h%3=(h%6)%3 := by omega
  dsimp only [chart]
  rw [e₂,e₃]
  generalize e : h%6=m
  have bound : m<6 := e ▸ Nat.mod_lt h (by decide)
  interval_cases m <;> first
    | exact ⟨.empty,by decide,by decide,by decide,by decide,by decide⟩
    | exact ⟨.oddEvenOdd,by decide,by decide,by decide,by decide,by decide⟩
    | exact ⟨.fourOdd,by decide,by decide,by decide,by decide,by decide⟩
    | exact ⟨.evenOdd,by decide,by decide,by decide,by decide,by decide⟩
    | exact ⟨.odd,by decide,by decide,by decide,by decide,by decide⟩
    | exact ⟨.threeOdd,by decide,by decide,by decide,by decide,by decide⟩

private theorem clockPhase (h n : ℕ) (sel : n%774840978=(chart h).clock) :
    let f:=chart h
    f.numerator+24*2^(f.steps+n)*309860722 ≡ 5*2^(f.steps+n) [MOD 1162261467] := by
  let f:=chart h
  have tot : Nat.totient 1162261467=774840978 := by
    exact (congrArg Nat.totient (by decide : 1162261467=(3:ℕ)^(18+1))).trans
      ((Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) 18).trans (by decide))
  have cyc : 2^n ≡ 2^f.clock [MOD 1162261467] := by
    change 2^n%1162261467=2^f.clock%1162261467
    rw [Nat.pow_totient_mod (by decide : 1<1162261467) (by decide : Nat.Coprime 2 1162261467),tot,sel]
  have full:=cyc.mul_left (2^f.steps)
  rw [←pow_add,←pow_add] at full
  let y:=Nat.powMod 2 (f.steps+f.clock) 1162261467
  have val : 2^(f.steps+n) ≡ y [MOD 1162261467] := by
    apply full.trans
    dsimp [y];rw [Nat.powMod_def];exact (Nat.mod_modEq _ _).symm
  have hc:= (chartFacts h).2.2.2.2.2
  change f.numerator+24*y*309860722 ≡ 5*y [MOD 1162261467] at hc
  exact (((val.mul_left 24).mul_right 309860722).add_left f.numerator).trans
    (hc.trans (val.mul_left 5).symm)

private theorem crossing {x y d a b : ℕ} (cp : a.Coprime b) (dpos : 0<d)
    (apos : 0<a) (bpos : 0<b) (e : x ≡ y [MOD d]) (L : ℕ) :
    ∃ i i' : ℕ, L < i ∧ L < i' ∧ x+d*a*i=y+d*b*i' := by
  have compat : x ≡ y [MOD (d*a).gcd (d*b)] := by
    rwa [Nat.gcd_mul_left,cp.gcd_eq_one,mul_one]
  let z := Nat.chineseRemainder' compat
  let delta := (x+y+1)*((d*a)*(d*b))
  have large : x+y+1≤delta := Nat.le_mul_of_pos_right _ (by positivity)
  have za : z.1+delta ≡ x [MOD d*a] := by
    apply (Nat.add_modEq_left_iff.mpr (show d*a∣delta from ⟨(x+y+1)*(d*b),by dsimp [delta];ring⟩)).trans z.2.1
  have zb : z.1+delta ≡ y [MOD d*b] := by
    apply (Nat.add_modEq_left_iff.mpr (show d*b∣delta from ⟨(x+y+1)*(d*a),by dsimp [delta];ring⟩)).trans z.2.2
  obtain ⟨i,hi⟩:=(Nat.modEq_iff_exists_eq_add (show x≤z.1+delta by omega)).mp za.symm
  obtain ⟨i',hi'⟩:=(Nat.modEq_iff_exists_eq_add (show y≤z.1+delta by omega)).mp zb.symm
  have la:=Nat.le_mul_of_pos_right (L+1) bpos
  have lb:=Nat.le_mul_of_pos_right (L+1) apos
  refine ⟨i+(L+1)*b,i'+(L+1)*a,by omega,by omega,?_⟩
  nlinarith only [hi,hi']


private theorem sourceSeed {H : ℕ} (cop : H.Coprime 387420489) (s : ℕ) :
    ∃ v, H*v ≡ 309860722 [MOD 387420489] ∧ v ≡ s [MOD 4] := by
  let x:=Nat.chineseRemainder cop 0 309860722
  obtain ⟨y,eqn⟩:=Nat.modEq_zero_iff_dvd.mp x.2.1
  let b:=Nat.chineseRemainder (by decide : Nat.Coprime 4 387420489) s y
  exact ⟨b.1,(b.2.2.mul_left H).trans (eqn ▸ x.2.2),b.2.1⟩

/-- The heights, original trits, odd-cofactor phase and reset alignment at both parents. -/
structure Aligned (h n v w : ℕ) : Prop where
  source_odd : Odd v
  return_odd : Odd w
  source_sign : (3^h*v)%4=3
  return_sign : (3^h*w)%4=3
  source_trit : (2^h*v)%387420489=309860722
  return_trit : (2^h*w)%387420489=309860722
  zeroPrefix : ZeroPrefix (chart h).steps (chart h).odds (chart h).numerator
  phase : (chart h).numerator+24*2^((chart h).steps+n)*309860722 ≡
    5*2^((chart h).steps+n) [MOD 1162261467]
  line : 3^(chart h).odds*(3^(2*(h/3-1)+5)*(2^(h%3)*v))+5*2^((chart h).steps+n)=
    (chart h).numerator+24*2^((chart h).steps+n)*(2^h*w)

open private returnedTrit from Collatz.Community.Ledger.TriplingLowerFirstCofactorReturn

/-- Every allowed clock at every height has aligned inputs and outputs above
any prescribed bound, with the physical sign and full ternary class at both. -/
theorem arbitrarily_large (h n L : ℕ) (hh : 40≤h) (sel : n%774840978=(chart h).clock) :
    ∃ v w : ℕ, L < v ∧ L < w ∧ Aligned h n v w := by
  let f:=chart h
  let r:=h%3
  let j:=h/3-1
  let H:=2^h
  let A:=3^(2*j+5)
  let E:=2^(f.steps+n)
  let F:=2^r*(3^f.odds*A)
  let G:=24*E*H
  let d:=3*(2^r*4)
  let a:=3^(f.odds+2*j+4)*387420489
  let b:=8*E*8^(j+1)
  have phase:=clockPhase h n sel
  change f.numerator+24*E*309860722 ≡ 5*E [MOD 1162261467] at phase
  obtain ⟨word,cl,so,sg,bin,_⟩:=chartFacts h
  have nr : 8≤n := cl.trans (sel ▸ Nat.mod_le n 774840978)
  have hr : r<3 := Nat.mod_lt _ (by decide)
  have hEq : h=3*(j+1)+r := by dsimp [j,r];omega
  have Hrep : H=8^(j+1)*2^r := by
    dsimp [H]
    conv_lhs => rw [hEq,pow_add,pow_mul]
    rfl
  have fEq : F*(4*387420489)=d*a := by
    dsimp [F,A,d,a]
    rw [Nat.add_assoc f.odds (2*j) 4,pow_add (3:ℕ) f.odds (2*j+4),show 2*j+5=2*j+4+1 by omega,pow_succ];ring
  have gEq : G*4=d*b := by dsimp [G,d,b];rw [Hrep];ring
  have cop : a.Coprime b := by
    have aa : a=3^(f.odds+2*j+4+18) := by dsimp [a];rw [pow_add _ _ 18];rfl
    have bb : b=2^(3+(f.steps+n)+3*(j+1)) := by dsimp [b,E];rw [pow_add (2:ℕ) (3+(f.steps+n)) (3*(j+1)),pow_add (2:ℕ) 3 (f.steps+n),pow_mul];ring
    rw [aa,bb];exact Nat.Coprime.pow _ _ (by decide)
  obtain ⟨seed,seedT,seedB⟩:=sourceSeed (H:=H) (Nat.Coprime.pow_left h (by decide)) f.sign
  have binD : 2^r*4 ∣ E := by
    change 2^r*2^2 ∣ 2^(f.steps+n)
    rw [←pow_add];exact Nat.pow_dvd_pow 2 (by omega)
  have a4 : A ≡ 3 [MOD 4] := by
    have per:=periodic (x:=3) (period:=2) (m:=4) (by decide) (2*j+5)
    rw [show (2*j+5)%2=1 by omega,pow_one] at per;exact per
  have matchB : F*seed+5*E ≡ f.numerator+G*f.sign [MOD 2^r*4] := by
    have part:=(a4.mul seedB).mul_left (3^f.odds)
    have lifted:=part.mul_left' (2^r)
    have left : F*seed ≡ f.numerator [MOD 2^r*4] := by
      apply Nat.ModEq.trans _ bin
      simpa [F,mul_assoc] using lifted
    have z0 : 5*E ≡ 0 [MOD 2^r*4] := Nat.modEq_zero_iff_dvd.mpr (binD.trans (dvd_mul_left _ _))
    have z1 : G*f.sign ≡ 0 [MOD 2^r*4] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      exact ((binD.trans (dvd_mul_left _ 24)).trans (dvd_mul_right _ H)).trans (dvd_mul_right _ _)
    exact left.add (z0.trans z1.symm)
  have matchT : F*seed+5*E ≡ f.numerator+G*f.sign [MOD 3] := by
    have Fz : F*seed ≡ 0 [MOD 3] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      dsimp [F,A];exact (((((show 3∣3^(2*j+5) from (Nat.pow_dvd_pow 3 (by clear * -j;omega : 1≤2*j+5)))).trans (dvd_mul_left _ _)).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _))
    have z1 : 24*E*309860722 ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr
      (((show 3∣24 by decide).trans (dvd_mul_right _ E)).trans (dvd_mul_right _ _))
    have z2 : G*f.sign ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr
      ((((show 3∣24 by decide).trans (dvd_mul_right _ E)).trans (dvd_mul_right _ H)).trans (dvd_mul_right _ _))
    have ph:=phase.of_dvd (show 3∣1162261467 by decide)
    have eqA : f.numerator ≡ 5*E [MOD 3] := by
      apply Nat.ModEq.trans _ ph
      simpa using (z1.symm.add_left f.numerator)
    exact (by simpa only [zero_add] using Fz.add (Nat.ModEq.refl (5*E)) :
      F*seed+5*E ≡ 5*E [MOD 3]).trans (by simpa using eqA.symm.add z2.symm)
  have dco : Nat.Coprime 3 (2^r*4) :=
    (Nat.Coprime.pow_right r (by decide : Nat.Coprime 3 2)).mul_right (by decide)
  have com : F*seed+5*E ≡ f.numerator+G*f.sign [MOD d] :=
    (Nat.modEq_and_modEq_iff_modEq_mul dco).mp ⟨matchT,matchB⟩
  have posd : 0<d := by dsimp [d];positivity
  have posa : 0<a := by dsimp [a];positivity
  have posb : 0<b := by dsimp [b,E];positivity
  obtain ⟨i,i',hi,hi',line⟩:=crossing cop posd posa posb com L
  let v:=seed+4*387420489*i
  let w:=f.sign+4*i'
  have vB : v ≡ f.sign [MOD 4] := (Nat.add_modEq_left_iff.mpr
    (show 4∣4*387420489*i from ⟨387420489*i,by ring⟩)).trans seedB
  have wB : w ≡ f.sign [MOD 4] := Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have vt : H*v ≡ 309860722 [MOD 387420489] := by
    apply Nat.ModEq.trans _ seedT
    exact (Nat.add_modEq_left_iff.mpr
      (show 387420489∣4*387420489*i from ⟨4*i,by ring⟩)).mul_left H
  have geo : 3^f.odds*(A*(2^r*v))+5*E=f.numerator+24*E*(H*w) := by
    rw [←fEq,←gEq] at line
    dsimp [F,G] at line
    dsimp [v,w];nlinarith only [line]
  have wt : (H*w)%387420489=309860722 :=
    returnedTrit (u:=2^r*v) (by dsimp [j];omega : 7≤j) geo phase
  have signs (u : ℕ) (ub : u ≡ f.sign [MOD 4]) : Odd u ∧ (3^h*u)%4=3 := by
    have odd:=ub.of_dvd (show 2∣4 by decide)
    have sign:=(periodic (x:=3) (m:=4) (period:=2) (by decide) h).mul ub
    exact ⟨Nat.odd_iff.mpr ((show u%2=f.sign%2 from odd).trans so),
      (show (3^h*u)%4=(3^(h%2)*f.sign)%4 from sign).trans sg⟩
  exact ⟨v,w,by dsimp [v];omega,by dsimp [w];omega,
    ⟨(signs v vB).1,(signs w wB).1,(signs v vB).2,(signs w wB).2,vt,wt,word,phase,geo⟩⟩

private theorem growth (t : ℕ) : (64+t)*64^t ≤ 64*81^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ,pow_succ]
    have aux:=Nat.mul_le_mul_right 81 ih
    have pos:=Nat.zero_le (t*64^t)
    have pos':=Nat.zero_le (64^t)
    nlinarith only [aux,pos,pos']

private theorem window (F G : ℕ) (fp : 0<F) (far : 4*F<G) :
    ∃ m : ℕ, G*64^m≤4*F*81^m ∧ 2*F*81^m≤G*64^m := by
  have existsHi : ∃ m : ℕ, G*64^m≤4*F*81^m := by
    let t:=64*G
    refine ⟨t,?_⟩
    have gr:=growth t
    have lo:=Nat.mul_le_mul_left (81^t) (show 1≤F from fp)
    dsimp [t] at gr ⊢
    dsimp [t] at lo
    nlinarith only [gr,lo,Nat.zero_le (64^(64*G))]
  let m:=Nat.find existsHi
  have yes:=Nat.find_spec existsHi
  change G*64^m≤4*F*81^m at yes
  refine ⟨m,yes,?_⟩
  have mp : 0 < m := by
    by_contra! h
    have e : m=0 := by omega
    rw [e] at yes;simp at yes;omega
  obtain ⟨l,hl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt mp)
  have small : ¬ G*64^l≤4*F*81^l := Nat.find_min existsHi (show l < m by omega)
  rw [hl,pow_succ,pow_succ]
  nlinarith only [small,Nat.zero_le (G*64^l)]

private theorem bandConsequence {h n v w : ℕ} (hh : 40≤h) (vp : 0<v) (wp : 0<w)
    (aligned : Aligned h n v w) (intercept : (chart h).numerator≤5*2^((chart h).steps+n))
    (lower : 24*2^((chart h).steps+n)*8^((h/3-1)+1) ≤
      4*(3^(chart h).odds*3^(2*(h/3-1)+5)))
    (upper : 2*(3^(chart h).odds*3^(2*(h/3-1)+5)) ≤ 24*2^((chart h).steps+n)*8^((h/3-1)+1)) :
    (2048*(2^h*v)-509)/81 < 38*(24*(2^h*w)-5) ∧
    ∀ (P : ℕ → Prop), (∀ x, P x ↔ P (shortcutStep x)) →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P ((2048*(2^h*v)-509)/81) →
      w<v ∧ shallowAdaptiveTriplingWeight ((2048*(2^h*w)-509)/81) <
        shallowAdaptiveTriplingWeight ((2048*(2^h*v)-509)/81) ∧ (P (9*(2^h*v)-1) ↔ P 1) := by
  let j:=h/3-1
  let r:=h%3
  let f:=chart h
  let E:=2^(f.steps+n)
  let H:=2^h
  have he : h=3*(j+1)+r := by dsimp [j,r];omega
  have rep (u : ℕ) : 8^(j+1)*(2^r*u)=H*u := by
    have t : 2^h=8^(j+1)*2^r := by
      conv_lhs => rw [he,pow_add,pow_mul]
      rfl
    dsimp [H];rw [t];ring
  have low:=Nat.mul_le_mul_right (2^r*v) lower
  change 24*E*8^(j+1)*(2^r*v)≤4*(3^f.odds*3^(2*j+5))*(2^r*v) at low
  rw [show 24*E*8^(j+1)*(2^r*v)=24*E*(H*v) by rw [←rep];ring] at low
  have line:=aligned.line
  change 3^f.odds*(3^(2*j+5)*(2^r*v))+5*E=f.numerator+24*E*(H*w) at line
  change f.numerator≤5*E at intercept
  have four : 24*E*(H*v) ≤24*E*(4*(H*w)) := by nlinarith only [line,low,intercept]
  have small := Nat.le_of_mul_le_mul_left four (show 0<24*E by dsimp [E];positivity)
  have cp : 0<H*v := by dsimp [H];positivity
  have cp' : 0<H*w := by dsimp [H];positivity
  refine ⟨?_,?_⟩
  · change (2048*(H*v)-509)/81 < 38*(24*(H*w)-5)
    clear * -small cp cp';omega
  · intro P hp below
    have st:=aligned.source_trit
    change (H*v)%387420489=309860722 at st
    rw [←rep v] at st
    have cc := aligned.line
    change 3^f.odds*(3^(2*j+5)*(2^r*v))+5*E=f.numerator+24*E*(H*w) at cc
    rw [←rep w] at cc
    change TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P ((2048*(H*v)-509)/81) at below
    rw [←rep v] at below
    have good:=smaller_parent hp (j:=j) (r:=r) (v:=v) (v':=w) (n:=n)
      (by dsimp [j];clear * -hh;omega) (he ▸ hh) vp wp aligned.zeroPrefix st cc aligned.phase upper below
    simpa only [rep] using good.2

/-- In every residue of the height modulo six, arbitrarily high physical returns
have arbitrarily large cofactors. The reset site's direct interval fee exceeds the
original budget, while the returned parent's actual shallow-adaptive weight is lower. -/
theorem beyond_interval (start : ℕ) (hs : 40 ≤ start) :
    ∃ h n : ℕ, start≤h ∧ h%6=start%6 ∧ n%774840978=(chart h).clock ∧
    ∀ L : ℕ, ∃ v w : ℕ, L < v ∧ L < w ∧ Aligned h n v w ∧
      (2048*(2^h*v)-509)/81 < 38*(24*(2^h*w)-5) ∧
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P ((2048*(2^h*v)-509)/81) →
        w<v ∧ shallowAdaptiveTriplingWeight ((2048*(2^h*w)-509)/81) <
          shallowAdaptiveTriplingWeight ((2048*(2^h*v)-509)/81) ∧ (P (9*(2^h*v)-1) ↔ P 1) := by
  let f:=chart start
  let j:=start/3-1
  let F:=3^f.odds*3^(2*j+5)
  let n:=f.clock+774840978*(4*F+f.numerator+1)
  let E:=2^(f.steps+n)
  let G:=24*E*8^(j+1)
  have clk : f.clock < 774840978 := by
    dsimp [f,chart];generalize e : start%6=x
    have bound : x<6 := e ▸ Nat.mod_lt start (by decide)
    interval_cases x <;> decide
  have sel : n%774840978=f.clock := by dsimp [n];rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt clk]
  have eb : n<E := by
    have tw : f.steps+n < 2^(f.steps+n) := Nat.lt_two_pow_self
    exact (Nat.le_add_left n f.steps).trans_lt tw
  have nn : 4*F<n ∧ f.numerator<n := by dsimp [n];omega
  have eg : E≤G := by
    have lo:=Nat.le_mul_of_pos_right (24*E) (show 0<8^(j+1) by positivity)
    dsimp [G];omega
  have inter : f.numerator≤5*E := by omega
  obtain ⟨m,lo,hi⟩:=window F G (by dsimp [F];positivity) (by omega)
  let h:=start+6*m
  have sh : start≤h := by dsimp [h];omega
  have six : h%6=start%6 := by dsimp [h];omega
  have cf : chart h=f := by dsimp [chart,f];rw [six]
  have je : h/3-1=j+2*m := by dsimp [h,j];omega
  have Fe : 3^(chart h).odds*3^(2*(h/3-1)+5)=F*81^m := by
    rw [cf,je,show 2*(j+2*m)+5=(2*j+5)+4*m by ring,pow_add (3:ℕ),pow_mul]
    dsimp [F];ring
  have Ge : 24*2^((chart h).steps+n)*8^((h/3-1)+1)=G*64^m := by
    rw [cf,je,show j+2*m+1=(j+1)+2*m by ring,pow_add (8:ℕ),pow_mul]
    change 24*E*((8:ℕ)^(j+1)*((8:ℕ)^2)^m)=G*64^m
    change 24*E*((8:ℕ)^(j+1)*(64:ℕ)^m)=(24*E*8^(j+1))*64^m
    exact (Nat.mul_assoc _ _ _).symm
  have sel' : n%774840978=(chart h).clock := cf ▸ sel
  refine ⟨h,n,sh,six,sel',?_⟩
  intro L
  obtain ⟨v,w,vp,wp,al⟩:=arbitrarily_large h n L (hs.trans sh) sel'
  refine ⟨v,w,vp,wp,al,bandConsequence (hs.trans sh) (by omega) (by omega) al ?_ ?_ ?_⟩
  · rwa [cf]
  · rw [Fe,Ge];nlinarith only [lo]
  · rw [Fe,Ge];nlinarith only [hi]

#print axioms arbitrarily_large
#print axioms beyond_interval
end CollatzConjecture.TriplingLowerFirstCofactorRays
