import Collatz.Community.Ledger.TriplingLowerFirstDeepSigned
import Collatz.Community.Ledger.TriplingTiedSixSurvey
import Collatz.Community.Ledger.TriplingSignedSixteenTransfer

namespace CollatzConjecture.TriplingLowerFirstTiedReentry
open Function TriplingTiedUniformInterval
open private eval from Collatz.Community.Ledger.TriplingTiedUniformInterval
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

/-- An interval certificate remains valid at any original parent that
pays the certified numerical interval. Only the binary prefix used in the
certificate is needed, even when the native tied parent has a shorter reset. -/
theorem certified_site {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B h t r n u : ℕ} (cert : Certified h t r n)
    (aligned : 3^h*u ≡ 1 [MOD 2^t]) (budget : 32*(2^h*u)≤9*B+37)
    (below : TriplingAgreementBelowWith W P B) : P (243*2^(h-5)*u-7) ↔ P 1 := by
  let a:=h-5
  let y:=243*2^a*r-7
  let stride:=243*2^(a+t)
  let p:=run n y stride
  obtain ⟨rp,small,_,depth,ar,positive,fee,slope⟩:=cert
  change 0<p.1 at positive
  change 342*p.1+37<32*2^h*r at fee
  change 342*p.2≤32*2^(h+t) at slope
  have modr : 3^h*r ≡ 1 [MOD 2^t] := ar.trans (Nat.mod_eq_of_lt (by omega : 1<2^t)).symm
  have rc : u ≡ r [MOD 2^t] := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow t h (by decide : Nat.Coprime 2 3)) (aligned.trans modr.symm)
  change u%2^t=r%2^t at rc
  let q:=u/(2^t)
  have shape:=Nat.mod_add_div u (2^t)
  rw [rc,Nat.mod_eq_of_lt small] at shape
  have ur : u=r+2^t*q:=shape.symm
  clear_value q
  let d:=a+t-n
  have ad : a+t=n+d := by dsimp [d];clear * -depth;omega
  let m:=243*2^d
  have sm : stride=2^n*m := by dsimp [stride,m];rw [ad,pow_add];ring
  have ya : 7≤243*2^a*r := by
    have z : 0<2^a*r := by positivity
    nlinarith only [z]
  have line : 243*2^a*u-7=y+2^n*m*q := by
    rw [←sm,ur]
    dsimp only [y,stride]
    have e : 243*2^a*(r+2^t*q)=243*2^a*r+243*2^(a+t)*q := by rw [pow_add];ring
    rw [e];clear * -ya;omega
  have pr : 32*(2^h*u)=32*2^h*r+32*2^(h+t)*q := by rw [ur,pow_add];ring
  have bound : 38*(p.1+p.2*q)<B := by
    have diff:=Nat.mul_le_mul_right q slope
    linarith only [budget,pr,fee,diff]
  have hit : shortcutStep^[n] (243*2^a*u-7)=p.1+p.2*q := by
    dsimp only [p];rw [line,sm];exact eval n y m q
  have same (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply];exact (hp x).trans (ih _)
  exact (hit ▸ same n (243*2^a*u-7)).trans (TriplingInitialInterval38.initial_interval hp hw below
    (show 0<p.1+p.2*q by clear * -positive;omega)
    (bound.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))

/-- A tied-width certificate applies inside the hard lower-first row. The
cofactor condition uses only the clock checked by the certificate. The budget
is the original lower-first budget. -/
theorem reentry {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {v k B m w h t r n u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w)
    (shape : w+1=3*(2^(h+1)*u)) (depth : 5≤h)
    (cert : Certified h t r n) (aligned : 3^h*u ≡ 1 [MOD 2^t])
    (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  let X:=2^(h+1)*u
  have vp : 0<v := by rw [physical];positivity
  have xp : 0<X := by change w+1=3*X at shape;clear * -shape;omega
  have phys : 16*X=1+3^30*v := by change w+1=3*X at shape;linarith only [inner,second,shape]
  have doubled : X=2*(2^h*u) := by dsimp only [X];rw [pow_succ'];ring
  have cap : 32*(2^h*u)≤9*B+37 := by linarith only [phys,doubled,parent,vp]
  have pa:=certified_site hp hw cert aligned cap below
  obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le depth
  let s:=2^j*u
  have xx : X=64*s := by dsimp only [X,s];rw [hj,show 5+j+1=6+j by ring,pow_add];ring
  have sm : 0<s := by clear * -xx xp;omega
  have compare:=TriplingLowerFirstDeepSigned.bridge hp hw physical parent inner second shape
    (show 64∣X from ⟨s,xx⟩) below
  have seven : shortcutStep^[7] (2*X-5)=243*2^(h-5)*u-7 := by
    have ineq : 2*X-5=123+2^7*(s-1) := by clear * -xx sm;omega
    rw [ineq,shortcutIterate_add_pow,show shortcutStep^[7] 123=236 by decide,
      show shortcutSlope 7 123=243 by decide,hj,show 5+j-5=j by clear * -j;omega]
    change 236+243*(s-1)=243*2^j*u-7
    rw [Nat.mul_assoc,show 2^j*u=s from rfl]
    clear * -sm;omega
  exact compare.trans ((label hp seven).trans pa)

/-- The existing finite-height tied proof pays an infinite progression at
each of these deep lower-first valuations using a reset of h+69 bits. -/
theorem surveyed_reentry {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {v k B m w h u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w)
    (shape : w+1=3*(2^(h+1)*u)) (lo : 41≤h) (hi : h≤1504)
    (good : h∉[48,57,59,66,72]) (aligned : 3^h*u ≡ 1 [MOD 2^(h+69)])
    (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  obtain ⟨r,cert⟩:=TriplingTiedUniformInterval.certifiedHeight (show 40≤h by clear * -lo;omega) hi good
  exact reentry hp hw physical parent inner second shape (by clear * -lo;omega) cert aligned below

#print axioms certified_site
#print axioms reentry
#print axioms surveyed_reentry
end CollatzConjecture.TriplingLowerFirstTiedReentry
