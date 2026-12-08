import Collatz.Community.Ledger.TriplingLowerFirstHeightFortyEightOdd

/-! Signed doubling and its return to the original interval at height forty-eight. -/

namespace CollatzConjecture.TriplingLowerFirstHeightFortyEightDoubling
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn

private theorem lowerTrace {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (16614243312377263208080961699839,20282409603651670423947251286016) n) ↔ P (value (32807174627761572097157396504422395,40050488079891865621049151777373584) n) :=
  join hp (16614243312377263208080961699839,20282409603651670423947251286016) (32807174627761572097157396504422395,40050488079891865621049151777373584) 101 1 (by decide) n

private theorem upperTrace {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (86128237331363732470691705451970543,105144011385330259477742550666706944) n) ↔ P (value (65614349255523144194314793008844795,80100976159783731242098303554747168) n) :=
  join hp (86128237331363732470691705451970543,105144011385330259477742550666706944) (65614349255523144194314793008844795,80100976159783731242098303554747168) 105 0 (by decide) n

/-- On this full residue modulo sixty-four, the lower signed label is paid and
the pair represents the comparison at the original parent. -/
theorem signed {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B Y u : ℕ}
    (phy : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u) (ur : u%64=35)
    (below : TriplingAgreementBelowWith W P B) :
    let z:=(3^34*u+5)/64
    (P (16*z-5)↔P 1) ∧ ((P B↔P (9*B-1)) ↔ (P (16*z-5)↔P (32*z-5))) := by
  let z:=(3^34*u+5)/64
  change (P (16*z-5)↔P 1) ∧ ((P B↔P (9*B-1)) ↔ (P (16*z-5)↔P (32*z-5)))
  have dy : (3^34*u+5)%64=0 := by rw [Nat.add_mod,Nat.mul_mod,ur];norm_num
  have ze : 64*z=3^34*u+5 := by
    have q:=Nat.mod_add_div (3^34*u+5) 64
    rw [dy,Nat.zero_add] at q
    exact q
  have crt : 3^70*v+404847491328797593985=2^70*z := by linarith only [ze,axis,fac]
  have vr : v%1180591620717411303424=967076241060699290135 := residue (r:=967076241060699290135) (by decide) crt (by decide)
  let n:=v/1180591620717411303424
  have ve : v=967076241060699290135+1180591620717411303424*n := by rw [←vr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have zz : z=2050448414235098256072337281526400+2503155504993241601315571986085849*n := by linarith only [ve,crt]
  have L:=lowerTrace hp n
  have U:=upperTrace hp n
  change P (16614243312377263208080961699839+20282409603651670423947251286016*n)↔P (32807174627761572097157396504422395+40050488079891865621049151777373584*n) at L
  change P (86128237331363732470691705451970543+105144011385330259477742550666706944*n)↔P (65614349255523144194314793008844795+80100976159783731242098303554747168*n) at U
  have ll : 2^34*v-1=16614243312377263208080961699839+20282409603651670423947251286016*n := by apply Nat.sub_eq_of_eq_add;linarith only [ve]
  have zl : 16*z-5=32807174627761572097157396504422395+40050488079891865621049151777373584*n := by apply Nat.sub_eq_of_eq_add;linarith only [zz]
  have uu : 81*(2^40*v)-17=86128237331363732470691705451970543+105144011385330259477742550666706944*n := by apply Nat.sub_eq_of_eq_add;linarith only [ve]
  have zu : 32*z-5=65614349255523144194314793008844795+80100976159783731242098303554747168*n := by apply Nat.sub_eq_of_eq_add;linarith only [zz]
  rw [←ll,←zl] at L
  rw [←uu,←zu] at U
  have pos : 0<v := by rw [phy];positivity
  have lo : P (16*z-5)↔P 1 := L.symm.trans
    (TriplingInitialInterval38.initial_interval hp hw below (by clear * -pos;omega)
      ((show 38*(2^34*v-1)<B by clear * -par pos;omega).trans_le
        ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have tr : (2^40*v)%729=1 := by
    rw [phy,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
  have eq:=geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) par (le_refl B) below
  exact ⟨lo,eq.trans ⟨fun e=>lo.trans (e.symm.trans U),fun e=>U.trans (e.symm.trans lo)⟩⟩

private theorem toGate63 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (63674717488906232570,86454509931071493696) n) ↔ P (value (23878019058339837214,32420441224151810136) n) :=
  join hp (63674717488906232570,86454509931071493696) (23878019058339837214,32420441224151810136) 3 0 (by decide) n

private theorem fromInterval63 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (849139635991871449,1152921504606846976) n) ↔ P (value (214902171525058534925,291783971017366291224) n) :=
  join hp (849139635991871449,1152921504606846976) (214902171525058534925,291783971017366291224) 57 0 (by decide) n

private theorem cell63 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u a : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745)
    (fac : Y=2^48*u) (loc : 256*a+147=3^36*u) (ur : u%16384=12067)
    (below : TriplingAgreementBelowWith W P B) : P (9*a+5)↔P 1 := by
  let n:=u/16384
  have ue : u=12067+16384*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  let donor:=value (849139635991871449,1152921504606846976) n
  have dp : 0<donor := by dsimp [donor,value];positivity
  have fee : 38*donor<B := by dsimp only [donor,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have paid:=TriplingInitialInterval38.initial_interval hp hw below dp
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have source : 9*a+5=value (63674717488906232570,86454509931071493696) n := by dsimp only [value];linarith only [loc,ue]
  rw [source]
  let gate:=value (23878019058339837214,32420441224151810136) n
  have cost : W gate≤gate := light_sound hw (c:=(23878019058339837214,32420441224151810136)) (by decide) n
  have ad : gate%9=1 := by dsimp only [gate,value];rw [Nat.add_mod,Nat.mul_mod];norm_num
  have small : gate<B := by dsimp only [gate,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have edge:=below gate (show 0<gate by dsimp [gate,value];positivity) ad
    (cost.trans_lt (small.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have qeq : 9*gate-1=value (214902171525058534925,291783971017366291224) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value,gate];ring
  rw [qeq] at edge
  exact (toGate63 hp n).trans (edge.trans ((fromInterval63 hp n).symm.trans paid))

private theorem toGate127 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (85288344971674105994,86454509931071493696) n) ↔ P (value (31983129364377789748,32420441224151810136) n) :=
  join hp (85288344971674105994,86454509931071493696) (31983129364377789748,32420441224151810136) 3 0 (by decide) n

private theorem fromInterval127 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (1137370012143583193,1152921504606846976) n) ↔ P (value (287848164279400107731,291783971017366291224) n) :=
  join hp (1137370012143583193,1152921504606846976) (287848164279400107731,291783971017366291224) 57 0 (by decide) n

private theorem cell127 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u a : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745)
    (fac : Y=2^48*u) (loc : 256*a+147=3^36*u) (ur : u%16384=16163)
    (below : TriplingAgreementBelowWith W P B) : P (9*a+5)↔P 1 := by
  let n:=u/16384
  have ue : u=16163+16384*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  let donor:=value (1137370012143583193,1152921504606846976) n
  have dp : 0<donor := by dsimp [donor,value];positivity
  have fee : 38*donor<B := by dsimp only [donor,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have paid:=TriplingInitialInterval38.initial_interval hp hw below dp
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have source : 9*a+5=value (85288344971674105994,86454509931071493696) n := by dsimp only [value];linarith only [loc,ue]
  rw [source]
  let gate:=value (31983129364377789748,32420441224151810136) n
  have cost : W gate≤gate := light_sound hw (c:=(31983129364377789748,32420441224151810136)) (by decide) n
  have ad : gate%9=1 := by dsimp only [gate,value];rw [Nat.add_mod,Nat.mul_mod];norm_num
  have small : gate<B := by dsimp only [gate,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have edge:=below gate (show 0<gate by dsimp [gate,value];positivity) ad
    (cost.trans_lt (small.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have qeq : 9*gate-1=value (287848164279400107731,291783971017366291224) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value,gate];ring
  rw [qeq] at edge
  exact (toGate127 hp n).trans (edge.trans ((fromInterval127 hp n).symm.trans paid))

private theorem toGate191 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (20447462523370485722,86454509931071493696) n) ↔ P (value (7667798446263932146,32420441224151810136) n) :=
  join hp (20447462523370485722,86454509931071493696) (7667798446263932146,32420441224151810136) 3 0 (by decide) n

private theorem fromInterval191 {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (272678883688447961,1152921504606846976) n) ↔ P (value (69010186016375389313,291783971017366291224) n) :=
  join hp (272678883688447961,1152921504606846976) (69010186016375389313,291783971017366291224) 57 0 (by decide) n

private theorem cell191 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u a : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745)
    (fac : Y=2^48*u) (loc : 256*a+147=3^36*u) (ur : u%16384=3875)
    (below : TriplingAgreementBelowWith W P B) : P (9*a+5)↔P 1 := by
  let n:=u/16384
  have ue : u=3875+16384*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  let donor:=value (272678883688447961,1152921504606846976) n
  have dp : 0<donor := by dsimp [donor,value];positivity
  have fee : 38*donor<B := by dsimp only [donor,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have paid:=TriplingInitialInterval38.initial_interval hp hw below dp
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have source : 9*a+5=value (20447462523370485722,86454509931071493696) n := by dsimp only [value];linarith only [loc,ue]
  rw [source]
  let gate:=value (7667798446263932146,32420441224151810136) n
  have cost : W gate≤gate := light_sound hw (c:=(7667798446263932146,32420441224151810136)) (by decide) n
  have ad : gate%9=1 := by dsimp only [gate,value];rw [Nat.add_mod,Nat.mul_mod];norm_num
  have small : gate<B := by dsimp only [gate,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have edge:=below gate (show 0<gate by dsimp [gate,value];positivity) ad
    (cost.trans_lt (small.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have qeq : 9*gate-1=value (69010186016375389313,291783971017366291224) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value,gate];ring
  rw [qeq] at edge
  exact (toGate191 hp n).trans (edge.trans ((fromInterval191 hp n).symm.trans paid))

private theorem deepTrace {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (42061090006138359146,86454509931071493696) n) ↔ P (value (648358800563534683,1332669751402954752) n) :=
  join hp (42061090006138359146,86454509931071493696) (648358800563534683,1332669751402954752) 6 19 (by decide) n

private theorem cell255 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u a : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745)
    (fac : Y=2^48*u) (loc : 256*a+147=3^36*u) (ur : u%16384=7971)
    (below : TriplingAgreementBelowWith W P B) : P (9*a+5)↔P 1 := by
  let n:=u/16384
  have ue : u=7971+16384*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  let donor:=value (648358800563534683,1332669751402954752) n
  have dp : 0<donor := by dsimp [donor,value];positivity
  have fee : 38*donor<B := by dsimp only [donor,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have paid:=TriplingInitialInterval38.initial_interval hp hw below dp
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have source : 9*a+5=value (42061090006138359146,86454509931071493696) n := by dsimp only [value];linarith only [loc,ue]
  rw [source]
  exact (deepTrace hp n).trans paid

/-- The height-forty-eight parent is paid whenever the signed parameter plus
one is divisible by sixty-four. -/
theorem paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c Y u : ℕ}
    (phy : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (phase : (3^48*u)%4=3) (div : 4096∣3^34*u+69)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  apply (TriplingLowerFirstHeightFortyEightOdd.reduced hp hw phy par cv axis fac phase below).mpr
  intro a loc _
  obtain ⟨b,hb⟩:=div
  have ur : u%4096=3875 := residue (r:=3875) (by decide) hb (by decide)
  have cases : u%16384=12067 ∨ u%16384=16163 ∨ u%16384=3875 ∨ u%16384=7971 := by clear * -ur;omega
  rcases cases with h|h|h|h
  · exact cell63 hp hw par axis fac loc h below
  · exact cell127 hp hw par axis fac loc h below
  · exact cell191 hp hw par axis fac loc h below
  · exact cell255 hp hw par axis fac loc h below

#print axioms signed
#print axioms paid
end CollatzConjecture.TriplingLowerFirstHeightFortyEightDoubling
