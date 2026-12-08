import Collatz.Community.Ledger.TriplingLowerFirstEvenFour
import Collatz.Community.Ledger.ClockTwo4510NestedExit

import Collatz.Community.Ledger.ClockTwo4510ThirdClockNeighbor

/-! Signed cofactor comparisons for the lower-first row at the original parent weight. -/

namespace CollatzConjecture.TriplingLowerFirstSignedCofactor

open Function
open private a b g h label end_h from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private unusualPhase from Collatz.Community.Ledger.ClockTwo4510NestedExit

private theorem deposit {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x,P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W) (r : ℕ)
    (charge : g r%4782969=4782952) (below : TriplingAgreementBelowWith W P (b r)) :
    (P (12*a r-5) ↔ P 1) ∧ (P (9*a r-1) ↔ P (243*(a r/4)-10)) := by
  let d:=86026+196608*r
  have rc : r=14+27*(r/27) := by
    have z:=Nat.mod_add_div (g r) 4782969
    rw [charge] at z
    unfold g at z
    clear * -z; omega
  have dw : W d≤d := by
    have q : d=2838538+5308416*(r/27) := by dsimp [d];clear * -rc;omega
    rw [q]; exact TriplingAffineRoute.light_sound hw (c:=(2838538,5308416)) (by decide) _
  have fee := (extendedTriplingWeight_ge (b r)).trans (hw.1 _)
  have pd:=below d (by dsimp [d];omega) (by dsimp [d];clear * -rc;omega)
    (dw.trans_lt ((show d<b r by dsimp [d,b];omega).trans_le fee))
  have dl : shortcutStep^[16] d=2872+6561*r := by
    rw [show d=86026+2^16*(3*r) by dsimp [d];ring,shortcutIterate_add_pow,
        show shortcutStep^[16] 86026=2872 by decide,show shortcutSlope 16 86026=2187 by decide];ring
  have dr : shortcutStep^[11] (9*d-1)=18*a r-7 := by
    rw [show 9*d-1=774233+2^11*(864*r) by dsimp [d];omega,shortcutIterate_add_pow,
        show shortcutStep^[11] 774233=91865 by decide,show shortcutSlope 11 774233=243 by decide]
    unfold a;omega
  have once : shortcutStep (12*a r-5)=18*a r-7 := by
    simp only [shortcutStep,Nat.even_iff];unfold a;split_ifs <;>omega
  have paid:=TriplingInitialInterval38.initial_interval hp hw below
    (show 0<2872+6561*r by omega) ((show 38*(2872+6561*r)<b r by unfold b;omega).trans_le fee)
  have co := (once ▸ hp (12*a r-5)).trans ((label hp dr).symm.trans (pd.symm.trans ((label hp dl).trans paid)))
  have hc : W (h r)≤h r:=TriplingAffineRoute.light_sound hw (c:=(61246,139968)) (by decide) r
  have hg:=below (h r) (by unfold h;omega) (by unfold h;omega)
    (hc.trans_lt ((show h r<b r by unfold h b;omega).trans_le fee))
  have qh : shortcutStep^[4] (9*h r-1)=243*(a r/4)-10 := by
    rw [show 9*h r-1=551213+2^4*(78732*r) by unfold h;omega,shortcutIterate_add_pow,
        show shortcutStep^[4] 551213=310058 by decide,show shortcutSlope 4 551213=9 by decide]
    unfold a;omega
  exact ⟨co,(label hp (end_h r)).symm.trans (hg.trans (label hp qh))⟩

theorem funded {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (s : ℕ) (depth : 16 ∣ 1+729*s)
    (charge : (10+9216*s)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    let C:=1+729*s
    (P (12*C-5) ↔ P 1) ∧ (P (9*C-1) ↔ P (243*(C/4)-10)) := by
  obtain ⟨z,hz⟩:=depth
  have si : s=7+16*(s/16) := by clear * -hz;omega
  let r:=s/16
  have ac : 1+729*s=a r := by unfold a;dsimp [r];clear * -si;omega
  have bc : 19+18432*s=b r := by unfold b;dsimp [r];clear * -si;omega
  have gc : 10+9216*s=g r := by unfold g;dsimp [r];clear * -si;omega
  exact ac.symm ▸ deposit hp hw r (gc ▸ charge) (bc ▸ below)

set_option maxHeartbeats 900000 in
theorem nested {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (s i k u v : ℕ) (hv : 0<v) (hu : Odd u)
    (dep : 1+729*s=2^(3*i+4)*v) (inner : 3^(2*i+5)*v=1+2^(k+2)*u)
    (charge : (10+9216*s)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    let x:=3^k*u
    (P (x-1) ↔ P 1) ∧ ((P (9*(1+729*s)-1) ↔ P 1) ↔ (P (x-1) ↔ P (3*x-1))) ∧
    (x%4=3 → (P (9*(1+729*s)-1) ↔ P 1)) ∧
    (x%4=1 → ((P (9*(1+729*s)-1) ↔ P 1) ↔ (P (x/4) ↔ P (9*(x/4)+2)))) := by
  let C:=1+729*s
  have fac : C=16*(2^(3*i)*v) := by dsimp [C];rw [dep,pow_add];ring
  obtain ⟨low,high⟩:=funded hp hw s ⟨_,fac⟩ charge below
  let A:=3*(C/4)
  have quad: C/4=4*(2^(3*i)*v) := by clear * -fac;omega
  have af : A=2^(3*i+2)*(3*v) := by dsimp [A];rw [quad,pow_add];ring
  have ou : 3^(2*i+5)*v=3^(2*i+4)*(3*v) := by
    rw [show 2*i+5=(2*i+4)+1 by omega,pow_succ];ring
  have ⟨rr,ss⟩:=ClockTwo4510NestedExit.lowLadderNestedClocks A _ i k u (3*v) hu.pos (by omega) af ou inner
  have aa : 16*A-5=12*C-5 := by dsimp [A];clear * -fac quad;omega
  have ab : 81*A-10=243*(C/4)-10 := by dsimp [A];clear * -C;omega
  rw [aa] at rr
  rw [ab] at ss
  have l:=(label hp rr).symm.trans low
  have hhi:=high.trans (label hp ss)
  have pair : (P (9*(1+729*s)-1) ↔ P 1) ↔ (P (3^k*u-1) ↔ P (3*(3^k*u)-1)) :=
    ⟨fun e=>l.trans (e.symm.trans hhi),fun e=>hhi.trans (e.symm.trans l)⟩
  exact ⟨l,pair,fun phase=>pair.mpr (adaptive_free_phase hp phase),fun phase=>pair.trans (unusualPhase hp phase)⟩

private theorem align {d r R : ℕ} (pr : 0<r) (res : R%2^d=r)
    (base : shortcutStep^[d] (3^12*r-1)=shortcutStep^[d] (3^13*r-1))
    (slope : shortcutSlope d (3^12*r-1)*3^12=shortcutSlope d (3^13*r-1)*3^13) :
    shortcutStep^[d] (3^12*R-1)=shortcutStep^[d] (3^13*R-1) := by
  let m:=R/2^d
  have rm : R=r+2^d*m:=((Nat.mod_add_div R (2^d)).symm).trans (congrArg (fun z=>z+2^d*m) res)
  have shift (a : ℕ) (pa : 0<a) : a*R-1=(a*r-1)+2^d*(a*m) := by
    rw [rm,mul_add,show a*(2^d*m)=2^d*(a*m) by ring]
    have pos:=Nat.mul_pos pa pr
    clear * -pos;omega
  rw [shift (3^12) (by decide),shift (3^13) (by decide),shortcutIterate_add_pow,shortcutIterate_add_pow,
      base,←Nat.mul_assoc,←Nat.mul_assoc,slope]

private theorem native {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x,P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {s v d : ℕ} (pos : 0<v) (height : 1+729*s=2^40*v)
    (met : shortcutStep^[d] (3^12*(3^29*v)-1)=shortcutStep^[d] (3^13*(3^29*v)-1))
    (below : TriplingAgreementBelowWith W P (19+18432*s)) : P (9*(1+729*s)-1) ↔ P 1 := by
  let C:=1+729*s
  have dc : 128∣C := ⟨2^33*v,by dsimp only [C];rw [height];ring⟩
  have eq : 1+3*(243*s)=C := by dsimp only [C];ring
  have t:=(TriplingTiedDeepBridge.fundedPair hp hw
    (show 81∣243*s from ⟨3*s,by ring⟩) (show 128∣1+3*(243*s) by rw [eq];exact dc)
    (show 10+64*(243*s)<19+18432*s by clear * -;omega) below).2
  rw [eq] at t
  have lo : shortcutStep^[41] (2*C-1)=3^41*v-1 := by
    dsimp only [C];rw [height,show 2*(2^40*v)=2^41*v by ring];exact adaptive_odd_shift _ _ pos
  have hi : shortcutStep^[40] (9*C-1)=3^42*v-1 := by
    dsimp only [C];rw [height,show 9*(2^40*v)=2^40*(9*v) by ring,
      adaptive_odd_shift 40 (9*v) (by clear * -pos;omega),show 3^40*(9*v)=3^42*v by ring]
  rw [show 3^12*(3^29*v)=3^41*v by ring,show 3^13*(3^29*v)=3^42*v by ring] at met
  have l:=label hp (rfl : shortcutStep^[d] (3^41*v-1)=_)
  have u:=label hp (rfl : shortcutStep^[d] (3^42*v-1)=_)
  rw [met] at l
  exact (label hp hi).trans ((u.trans l.symm).trans ((label hp lo).symm.trans t))

private theorem nativeCases {R k u : ℕ} (inner : R=1+2^(k+2)*u) (odd : Odd u)
    (phase : (3^k*u)%4=1) (cases : 41≤k ∨ k=28 ∨ k=37) :
    ∃ d, shortcutStep^[d] (3^12*R-1)=shortcutStep^[d] (3^13*R-1) := by
  rcases cases with big | rfl | rfl
  · have dk : 43≤k+2 := by omega
    obtain ⟨j,e⟩:=Nat.exists_eq_add_of_le dk
    have res : R%(2^43)=1 := by rw [inner,e,pow_add];simp [Nat.mul_assoc]
    exact ⟨43,align (by decide) res (by decide) (by decide)⟩
  · obtain ⟨v,hv⟩:=odd
    have a : R=1073741825+2^31*v := by rw [inner,hv];ring
    have res : R%(2^31)=1073741825 := by rw [a,Nat.add_mul_mod_self_left];decide
    exact ⟨31,align (by decide) res (by decide) (by decide)⟩
  · have ur : (3*(u%4))%4=1 := ((Nat.mul_mod (3^37) u 4).symm).trans phase
    have three : u%4=3 := by clear * -ur;omega
    have f:=Nat.mod_add_div u 4
    rw [three] at f
    have a : R=1649267441665+2^41*(u/4) := calc
      _ = 1+2^(37+2)*(3+4*(u/4)) := inner.trans (congrArg (fun t=>1+2^(37+2)*t) f.symm)
      _ = _ := by ring
    have res : R%(2^41)=1649267441665 := by rw [a,Nat.add_mul_mod_self_left];decide
    exact ⟨41,align (by decide) res (by decide) (by decide)⟩

private theorem seventh (x w : ℕ) (odd : Odd w) (shape : 9*x=1+2^7*w) :
    shortcutStep^[8] (x-1)=shortcutStep^[8] (3*x-1) := by
  obtain ⟨v,hv⟩:=odd
  have xx : x=185+256*(x/256) := by omega
  rw [show x-1=184+2^8*(x/256) by clear * -xx;omega,
      show 3*x-1=554+2^8*(3*(x/256)) by clear * -xx;omega,shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[8] 184=20 by decide,show shortcutStep^[8] 554=20 by decide,
      show shortcutSlope 8 184=27 by decide,show shortcutSlope 8 554=9 by decide]
  ring

private theorem thirty {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x,P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {s v k u H w : ℕ} (hv : 0<v) (hwpos : 0<w) (hk : k<41) (hH : 30≤H)
    (shape : 1+729*s=2^40*v) (inner : 3^29*v=1+2^(k+2)*u)
    (third : 9*(3^k*u)=1+2^H*w) (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    P w ↔ P 1 := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hH
  let z:=2^j*w
  let x:=3^k*u
  have s30 : 9*x=1+2^30*z := by simpa only [x,z,pow_add,Nat.mul_assoc] using third
  let q:=(z+1)/9
  have zm : (z+1)%9=0 := by
    have eq : (z+1)%9=(9*x)%9 := by
      rw [s30,show 1+2^30*z=(z+1)+9*(119304647*z) by ring,Nat.add_mul_mod_self_left]
    simpa using eq
  have zq : z+1=9*q := by dsimp only [q];clear * -zm;omega
  have pz : 0<z := by dsimp only [z];positivity
  have pq : 0<q := by clear * -zq;omega
  let n:=4*q-1
  have nn : n+1=4*q := by dsimp only [n];clear * -pq;omega
  have qn : 2^28*n<x := by linarith only [s30,zq,nn]
  have vv : (2^51-509)*v ≤ 81*(19+18432*s) := by
    have b : 81*(19+18432*s)+509=2^51*v := calc
      _ = 2048*(1+729*s) := by ring
      _ = _ := by rw [shape];ring
    clear * -hv b
    omega
  have tab : ∀ k : Fin 41, 38*81*3^(29+k.val)≤(2^51-509)*2^(k.val+2)*2^28 := by decide
  have fee:=tab ⟨k,hk⟩
  have small : 38*n<19+18432*s := by
    apply Nat.lt_of_mul_lt_mul_left (a:=81*2^(k+2)*2^28)
    calc
      _ = (38*81*2^(k+2))*(2^28*n) := by ring
      _ < (38*81*2^(k+2))*x := Nat.mul_lt_mul_of_pos_left qn (by positivity)
      _ = (38*81*3^k)*(2^(k+2)*u) := by dsimp only [x];ring
      _ < (38*81*3^k)*(3^29*v) := Nat.mul_lt_mul_of_pos_left (by clear * -inner;omega) (by positivity)
      _ = (38*81*3^(29+k))*v := by rw [pow_add];ring
      _ ≤ ((2^51-509)*2^(k+2)*2^28)*v := Nat.mul_le_mul_right _ fee
      _ = (2^(k+2)*2^28)*((2^51-509)*v) := by ring
      _ ≤ (2^(k+2)*2^28)*(81*(19+18432*s)) := Nat.mul_le_mul_left _ vv
      _ = _ := by ring
  have it : shortcutStep^[2] n=z := by
    change shortcutStep^[2] (2^2*q-1)=z
    rw [adaptive_odd_shift 2 q pq]
    clear * -zq;omega
  have paid:=TriplingInitialInterval38.initial_interval hp hw below (show 0<n by dsimp only [n];clear * -pq;omega)
    (small.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have step : shortcutStep^[j] z=w:=shortcutFork_halvings j w
  exact (label hp step).symm.trans ((label hp it).symm.trans paid)

/-- At height forty the complementary comparison is equivalent to the odd-part
label in a finite range of the two valuation clocks. -/
theorem heightForty {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x,P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {s v : ℕ} (pos : 0<v) (height : 1+729*s=2^40*v) (phase : v%4=3)
    (charge : (10+9216*s)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    (P (9*(1+729*s)-1) ↔ P 1) ↔
    ∀ k u H w : ℕ, Odd u → 3^29*v=1+2^(k+2)*u → (3^k*u)%4=1 →
      Odd w → 9*(3^k*u)=1+2^H*w →
      k<41 → k≠28 → k≠37 → 2≤H → H<30 → H≠7 → (P w ↔ P 1) := by
  let target:=P (9*(1+729*s)-1) ↔ P 1
  have eqv (k u H w : ℕ) (hu : Odd u) (bi : 3^29*v=1+2^(k+2)*u) (hh : 2≤H)
      (ci : 9*(3^k*u)=1+2^H*w) : target ↔ (P w ↔ P 1) := by
    have p:=nested hp hw s 12 k u v pos hu height bi charge below
    have t:=label hp (ClockTwo4510ThirdClockNeighbor.thirdClock _ H w hh ci)
    exact p.2.1.trans ⟨fun pair => t.symm.trans (pair.symm.trans p.1),
        fun paid => p.1.trans (t.trans paid).symm⟩
  constructor
  · intro pt k u H w hu bi _ _ ci _ _ _ hh _ _
    exact (eqv k u H w hu bi hh ci).mp pt
  intro residual
  let R:=3^29*v
  have pR : 0<R/4 := by dsimp only [R];clear * -pos;omega
  obtain ⟨k,u,hu,ku⟩:=Nat.exists_eq_two_pow_mul_odd pR.ne'
  have rmod : R%4=1 := by dsimp only [R];rw [Nat.mul_mod,phase];decide
  have bi : 3^29*v=1+2^(k+2)*u := by
    rw [pow_add,show 2^k*2^2*u=4*(2^k*u) by ring,←ku]
    exact ((Nat.mod_add_div R 4).symm).trans (congrArg (fun z=>z+4*(R/4)) rmod)
  have p:=nested hp hw s 12 k u v pos hu height bi charge below
  let x:=3^k*u
  have xo : Odd x:=Odd.mul (Odd.pow (by decide : Odd (3:ℕ))) hu
  by_cases x3 : x%4=3
  · exact p.2.2.1 x3
  have x1 : x%4=1 := by obtain ⟨z,hz⟩:=xo;clear * -hz x3;omega
  by_cases cover : 41≤k ∨ k=28 ∨ k=37
  · obtain ⟨d,met⟩:=nativeCases bi hu x1 cover
    exact native hp hw pos height met below
  have small : k<41 := by clear * -cover;omega
  have pp : 0<(9*x-1)/4 := by clear * -x1;omega
  obtain ⟨j,w,ow,jw⟩:=Nat.exists_eq_two_pow_mul_odd pp.ne'
  let H:=j+2
  have hH : 2≤H := by dsimp only [H];clear * -;omega
  have ci : 9*x=1+2^H*w := by
    dsimp only [H];rw [pow_add,show 2^j*2^2*w=4*(2^j*w) by ring,←jw]
    clear * -x1;omega
  by_cases seven : H=7
  · have c7 : 9*x=1+2^7*w:=seven ▸ ci
    have join:=seventh x w ow c7
    have l:=label hp (rfl : shortcutStep^[8] (x-1)=_)
    rw [join] at l
    exact p.2.1.mpr (l.trans (label hp (rfl : shortcutStep^[8] (3*x-1)=_)).symm)
  apply (eqv k u H w hu bi hH ci).mpr
  by_cases large : 30≤H
  · exact thirty hp hw pos ow.pos small large height bi ci below
  exact residual k u H w hu bi x1 ow ci small (fun h=>cover (Or.inr (Or.inl h)))
    (fun h=>cover (Or.inr (Or.inr h))) hH (by clear * -large;omega) seven

#print axioms funded
#print axioms nested
#print axioms heightForty
end CollatzConjecture.TriplingLowerFirstSignedCofactor
