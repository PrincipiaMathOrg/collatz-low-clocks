import Collatz.Community.Ledger.TriplingLowerFirstMiddleGate

/-! A signed minus-five return at the original height-forty budget. -/

namespace CollatzConjecture.TriplingLowerFirstDeepSigned
open Function
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private affine from Collatz.Community.Ledger.TriplingLowerFirstMiddleGate

private theorem cofactorPhase {v m w X : ℕ} (inner : 3^29*v=1+4*m)
    (second : 9*m=1+4*w) (shape : w+1=3*X) (deep : 64∣X) :
    16*X=1+3^30*v ∧ v ≡ 631 [MOD 1024] := by
  obtain ⟨z,hz⟩:=deep
  have zpos : 0<z := by clear * -shape hz;omega
  have eq : 16*X=1+3^30*v := by linarith only [inner,second,shape]
  have modv : 3^30*v ≡ 3^30*631 [MOD 1024] := by
    change (3^30*v)%1024=1023
    have h : 3^30*v=1023+1024*(z-1) := by
      have zm : z=z-1+1 := by clear * -zpos;omega
      linarith only [hz,eq,zm]
    rw [h,Nat.add_mul_mod_self_left]
  have vr : v ≡ 631 [MOD 1024] := Nat.ModEq.cancel_left_of_coprime (by decide) modv
  exact ⟨eq,vr⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- On the second-clock-two row, one original-budget gate transports the
unpaid label to the signed minus-five site whenever 64 divides X. -/
theorem bridge {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v k B m w X : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w)
    (shape : w+1=3*X) (deep : 64∣X) (below : TriplingAgreementBelowWith W P B) :
    P w ↔ P (2*X-5) := by
  let d:=24*(2^40*v)-5
  have vp : 0<v := by rw [physical];positivity
  have dd : d=24695038275888214966267+40893439919439734636544*k := by
    dsimp only [d];rw [physical];clear * -k;omega
  have light : W d≤d := by
    rw [dd];exact TriplingAffineRoute.light_sound hw (c:=(24695038275888214966267,40893439919439734636544)) (by decide) k
  have strict : d<B := (Nat.sub_le (24*(2^40*v)) 5).trans_lt (by linarith only [vp,parent])
  have gate:=below d (by rw [dd];positivity) (by rw [dd];clear * -k;omega)
    (light.trans_lt (strict.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  obtain ⟨z,hz⟩:=deep
  have zpos : 0<z := by clear * -shape hz;omega
  obtain ⟨eq,vr⟩:=cofactorPhase inner second shape ⟨z,hz⟩
  change v%1024=631 at vr
  let j:=v/1024
  have vrep : v=631+1024*j := by
    have a:=Nat.mod_add_div v 1024;rw [vr] at a;exact a.symm
  clear_value j
  have xrep : X=8119831521982720+13177032454057536*j := by linarith only [eq,vrep]
  have dr : d=16651004091039739+27021597764222976*j := by
    dsimp only [d];rw [vrep];clear * -j;omega
  have wr : w=24359494565948159+39531097362172608*j := by linarith only [shape,xrep]
  have left : shortcutStep^[47] d=w := by rw [dr,wr];exact affine (by decide) (by decide) (by decide) j
  have nr : 48*X-94=389751913055170466+632497557794761728*j := by
    rw [xrep];clear * -j;omega
  have upper : shortcutStep^[43] (9*d-1)=48*X-94 := by
    rw [show 9*d-1=149859036819357650+243194379878006784*j by rw [dr];clear * -j;omega,nr]
    exact affine (by decide) (by decide) (by decide) j
  let l:=z-1
  have xz : X=64+64*l := by dsimp only [l];clear * -hz zpos;omega
  clear_value l
  have hi : shortcutStep^[10] (48*X-94)=236+243*l := by
    rw [show 48*X-94=2978+3072*l by rw [xz];clear * -l;omega]
    exact affine (by decide) (by decide) (by decide) l
  have lo : shortcutStep^[7] (2*X-5)=236+243*l := by
    rw [show 2*X-5=123+128*l by rw [xz];clear * -l;omega]
    exact affine (by decide) (by decide) (by decide) l
  exact (label hp left).symm.trans (gate.trans ((label hp upper).trans ((label hp hi).trans (label hp lo).symm)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The smaller tied parent's lower arm is interval-paid, and its upper arm
has the original label. This equivalence covers every cofactor with 64 dividing X. -/
theorem tiedPair {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v k B m w X b : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w)
    (shape : w+1=3*X) (deep : 64∣X) (tied : 9*b+37=16*X)
    (below : TriplingAgreementBelowWith W P B) :
    (P b ↔ P 1) ∧ ((P w ↔ P 1) ↔ (P b ↔ P (9*b-1))) := by
  have mid:=bridge hp hw physical parent inner second shape deep below
  obtain ⟨eq,vr0⟩:=cofactorPhase inner second shape deep
  have bin : v ≡ 22135 [MOD 1024] := vr0.trans (by decide)
  have tri : v ≡ 22135 [MOD 243] := by
    change v%243=22
    rw [physical,Nat.add_mod,Nat.mul_mod];norm_num
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 1024 243)).mp ⟨bin,tri⟩
  change v%248832=22135 at both
  let j:=v/248832
  have vr : v=22135+248832*j := by have h:=Nat.mod_add_div v 248832; rw [both] at h;exact h.symm
  clear_value j
  have xr : X=284837513057190976+3202018886335981248*j := by linarith only [eq,vr]
  have br : b=506377800990561731+5692478020152855552*j := by linarith only [tied,xr]
  let n:=12819853105947263+144115188075855872*j
  have low : shortcutStep^[6] b=213628134792893231+2401514164751985936*j := by
    rw [br];exact affine (by decide) (by decide) (by decide) j
  have donor : shortcutStep^[53] n=213628134792893231+2401514164751985936*j :=
    affine (by decide) (by decide) (by decide) j
  have paid := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<n by dsimp only [n];positivity)
    ((show 38*n<B by dsimp only [n];linarith only [parent,vr,Nat.zero_le j]).trans_le
      ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have l := (label hp low).trans ((label hp donor).symm.trans paid)
  have up : shortcutStep^[6] (9*b-1)=640884404378679691+7204542494255957808*j := by
    rw [show 9*b-1=4557400208915055578+51232302181375699968*j by rw [br];clear * -j;omega]
    exact affine (by decide) (by decide) (by decide) j
  have other : shortcutStep^[3] (2*X-5)=640884404378679691+7204542494255957808*j := by
    rw [show 2*X-5=569675026114381947+6404037772671962496*j by rw [xr];clear * -j;omega]
    exact affine (by decide) (by decide) (by decide) j
  have r:=mid.trans ((label hp other).trans (label hp up).symm)
  exact ⟨l,⟨fun h=>l.trans (h.symm.trans r),fun h=>r.trans (h.symm.trans l)⟩⟩

end CollatzConjecture.TriplingLowerFirstDeepSigned
#print axioms CollatzConjecture.TriplingLowerFirstDeepSigned.bridge
#print axioms CollatzConjecture.TriplingLowerFirstDeepSigned.tiedPair
