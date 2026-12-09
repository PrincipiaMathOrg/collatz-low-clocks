import Collatz.Community.Ledger.TriplingLowerFirstHeightFortyEightDoubling

/-! Two residual cofactor branches for physical height forty-eight. -/

namespace CollatzConjecture.TriplingLowerFirstHeightFortyEightTwoBranches
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private double_label from Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

private theorem donorLower {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (347027371286826547,547187354725515264) n) ↔ P (value (73201086130814975,115422332637413376) n) :=
  join hp (347027371286826547,547187354725515264) (73201086130814975,115422332637413376) 7 0 (by decide) n

private theorem donorUpper {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (3123246341581438922,4924686192529637376) n) ↔ P (value (292804344523259899,461689330549653504) n) :=
  join hp (3123246341581438922,4924686192529637376) (292804344523259899,461689330549653504) 5 0 (by decide) n

private theorem donor {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (below : TriplingAgreementBelowWith W P B) : P (3*2^46*u-5)↔P 1 := by
  have crt : 2^64*u+938=2187*(3^29*v+9) := by linarith only [axis,fac]
  have ur : u%2187=1387 := residue (r:=1387) (by decide) crt (by decide)
  let n:=u/2187
  have ue : u=1387+2187*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  let gate:=value (347027371286826547,547187354725515264) n
  let entry:=value (73201086130814975,115422332637413376) n
  have fee : 38*entry<B := by dsimp only [entry,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have lo:=TriplingInitialInterval38.initial_interval hp hw below (show 0<entry by dsimp [entry,value];positivity)
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have raw : W gate≤gate := light_sound hw (c:=(347027371286826547,547187354725515264)) (by decide) n
  have ad : gate%9=1 := by dsimp only [gate,value];rw [Nat.add_mod,Nat.mul_mod];norm_num
  have price : gate<B := by dsimp only [gate,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have edge:=below gate (show 0<gate by dsimp [gate,value];positivity) ad
    (raw.trans_lt (price.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have q : 9*gate-1=value (3123246341581438922,4924686192529637376) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [gate,value];ring
  have d : 3*2^46*u-5=value (292804344523259899,461689330549653504) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ue]
  rw [q] at edge
  rw [d]
  exact (donorUpper hp n).symm.trans (edge.symm.trans ((donorLower hp n).trans lo))

private theorem physicalResidue {x u A K O m r M R : ℕ} (line : K*x=A*u+O)
    (xr : x%m=r) (mod : M=K*m) (co : Nat.Coprime M A)
    (check : K*r ≡ A*R+O [MOD M]) (small : R<M) : u%M=R := by
  have xx : x=r+m*(x/m) := by rw [←xr];exact (Nat.mod_add_div _ _).symm
  have modEq : A*u+O ≡ K*r [MOD M] := by
    change (A*u+O)%M=_
    rw [←line,xx,Nat.mul_add,←Nat.mul_assoc,←mod]
    exact Nat.add_mul_mod_self_left _ _ _
  have e : u ≡ R [MOD M] := Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_right_cancel' O (modEq.trans check))
  exact (show u%M=R%M from e).trans (Nat.mod_eq_of_lt small)

private theorem fromUpper {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B Y u b : ℕ}
    (phy : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u) (eq : 1024*b=3^34*u+69)
    (high : P (512*b-37)↔P 1) (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have line : 3^34*u+69=64*(16*b) := by linarith only [eq]
  have ur : u%64=35 := residue (r:=35) (by decide) line (by decide)
  obtain ⟨lo,form⟩:=TriplingLowerFirstHeightFortyEightDoubling.signed hp hw phy par axis fac ur below
  have uu : 32*((3^34*u+5)/64)-5=512*b-37 := by clear * -eq;omega
  rw [uu] at form
  exact form.mpr (lo.trans high.symm)

private theorem h4oneTrace {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (6695888452416127451,34154868120917133312) n) ↔ P (value (56506101574664153,288230376151711744) n) :=
  join hp (6695888452416127451,34154868120917133312) (56506101574664153,288230376151711744) 11 58 (by decide) n

private theorem h4one {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u b : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (eq : 1024*b=3^34*u+69) (ur : u%4096=803) (below : TriplingAgreementBelowWith W P B) :
    P (512*b-37)↔P 1 := by
  let n:=u/4096
  have ue : u=803+4096*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have start : 512*b-37=value (6695888452416127451,34154868120917133312) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [eq,ue]
  rw [start]
  apply (h4oneTrace hp n).trans
  have fee : 38*value (56506101574664153,288230376151711744) n<B := by dsimp only [value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  exact TriplingInitialInterval38.initial_interval hp hw below (by dsimp [value];positivity)
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))

private theorem h4threeTrace {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (23773322512874694107,68309736241834266624) n) ↔ P (value (601863868951560187,1729382256910270464) n) :=
  join hp (23773322512874694107,68309736241834266624) (601863868951560187,1729382256910270464) 12 59 (by decide) n

private theorem h4three {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u b : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (eq : 1024*b=3^34*u+69) (ur : u%8192=2851) (below : TriplingAgreementBelowWith W P B) :
    P (512*b-37)↔P 1 := by
  let n:=u/8192
  have ue : u=2851+8192*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have start : 512*b-37=value (23773322512874694107,68309736241834266624) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [eq,ue]
  rw [start]
  apply (h4threeTrace hp n).trans
  have en : 3*2^46*u-5=value (601863868951560187,1729382256910270464) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ue]
  rw [←en]
  exact donor hp hw par axis fac below

private theorem h5shortTrace {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (49389473603562544091,68309736241834266624) n) ↔ P (value (416794071764303833,576460752303423488) n) :=
  join hp (49389473603562544091,68309736241834266624) (416794071764303833,576460752303423488) 12 59 (by decide) n

private theorem h5short {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u b : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (eq : 1024*b=3^34*u+69) (ur : u%8192=5923) (below : TriplingAgreementBelowWith W P B) :
    P (512*b-37)↔P 1 := by
  let n:=u/8192
  have ue : u=5923+8192*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have start : 512*b-37=value (49389473603562544091,68309736241834266624) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [eq,ue]
  rw [start]
  apply (h5shortTrace hp n).trans
  have fee : 38*value (416794071764303833,576460752303423488) n<B := by dsimp only [value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  exact TriplingInitialInterval38.initial_interval hp hw below (by dsimp [value];positivity)
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))

private theorem minusSeventeenTrace {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (17049580397604953940747349373915,18776837322052103820942357037056) n) ↔ P (value (431640399298245308586425057275,475368975085586025561263702016) n) :=
  join hp (17049580397604953940747349373915,18776837322052103820942357037056) (431640399298245308586425057275,475368975085586025561263702016) 16 63 (by decide) n

private theorem minusSeventeen {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u b : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (eq : 1024*b=3^34*u+69) (ur : u%2251799813685248=2044659667879715) (below : TriplingAgreementBelowWith W P B) :
    P (512*b-37)↔P 1 := by
  let n:=u/2251799813685248
  have ue : u=2044659667879715+2251799813685248*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have start : 512*b-37=value (17049580397604953940747349373915,18776837322052103820942357037056) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [eq,ue]
  rw [start]
  apply (minusSeventeenTrace hp n).trans
  have en : 3*2^46*u-5=value (431640399298245308586425057275,475368975085586025561263702016) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [ue]
  rw [←en]
  exact donor hp hw par axis fac below

private theorem binaryShortTrace {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (131579786607255442928603,139898339823276578045952) n) ↔ P (value (555195986316003114979,590295810358705651712) n) :=
  join hp (131579786607255442928603,139898339823276578045952) (555195986316003114979,590295810358705651712) 22 68 (by decide) n

private theorem binaryShort {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u b : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (eq : 1024*b=3^34*u+69) (ur : u%16777216=15779619) (below : TriplingAgreementBelowWith W P B) :
    P (512*b-37)↔P 1 := by
  let n:=u/16777216
  have ue : u=15779619+16777216*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have start : 512*b-37=value (131579786607255442928603,139898339823276578045952) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [eq,ue]
  rw [start]
  apply (binaryShortTrace hp n).trans
  have fee : 38*value (555195986316003114979,590295810358705651712) n<B := by dsimp only [value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  exact TriplingInitialInterval38.initial_interval hp hw below (by dsimp [value];positivity)
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))

private theorem binaryLongTrace {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (1740410694574936090457051,4476746874344850497470464) n) ↔ P (value (7343597805441118109667,18889465931478580854784) n) :=
  join hp (1740410694574936090457051,4476746874344850497470464) (7343597805441118109667,18889465931478580854784) 22 68 (by decide) n

private theorem binaryLong {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u b : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (eq : 1024*b=3^34*u+69) (ur : u%536870912=208717603) (below : TriplingAgreementBelowWith W P B) :
    P (512*b-37)↔P 1 := by
  let n:=u/536870912
  have ue : u=208717603+536870912*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  have start : 512*b-37=value (1740410694574936090457051,4476746874344850497470464) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [eq,ue]
  rw [start]
  apply (binaryLongTrace hp n).trans
  have fee : 38*value (7343597805441118109667,18889465931478580854784) n<B := by dsimp only [value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  exact TriplingInitialInterval38.initial_interval hp hw below (by dsimp [value];positivity)
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))

private theorem price {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {g : ℕ}
    (binary : g%4=3) (tr : g%243=235) (m1 : g%1099511627776≠1099511627775)
    (m17 : g%1099511627776≠1099511627759) (m13 : g%8192≠2031) (m18 : g%262144≠194543) : W g≤g := by
  have tw (M r : ℕ) (dv : 4∣M) (diff : r%4≠3) : g%M≠r := by
    intro h;apply diff;rw [←h,Nat.mod_mod_of_dvd _ dv,binary]
  have te (r : ℕ) (diff : r%243≠235) : g%4782969≠r := by
    intro h;apply diff;rw [←h,Nat.mod_mod_of_dvd _ (by decide : 243∣4782969),tr]
  apply hw.2.2 _ _ (Or.inl (by rw [binary];decide)) m18
  simp only [extendedTriplingWeight,m13,m1,m17,tw 16 1 (by decide) (by decide),
    te 1 (by decide),te 4782952 (by decide),tw 1099511627776 0 (by decide) (by decide),
    tw 1099511627776 1099511627768 (by decide) (by decide),ite_false,one_mul]

private theorem gateReturn {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (128563695612592089,144115188075855872) n) ↔ P (value (32537189639204602910,36472996377170786403) n) :=
  join hp (128563695612592089,144115188075855872) (32537189639204602910,36472996377170786403) 57 0 (by decide) n

private theorem fromGate {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y u t g : ℕ}
    (par : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (tt : 2048*t=3^34*u+69) (gg : g+8=243*t) (raw : W g≤g)
    (below : TriplingAgreementBelowWith W P B) : P (2*g)↔P 1 := by
  have ur : u%2048=1827 := residue (r:=1827) (by decide) tt.symm (by decide)
  let n:=u/2048
  have ue : u=1827+2048*n := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  clear_value n
  let entry:=value (128563695612592089,144115188075855872) n
  have fee : 38*entry<B := by dsimp only [entry,value];linarith only [par,axis,fac,ue,Nat.zero_le n]
  have lo:=TriplingInitialInterval38.initial_interval hp hw below (show 0<entry by dsimp [entry,value];positivity)
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have gp : 0<g := by clear * -gg;omega
  have ad : g%9=1 := by clear * -gg;omega
  have sm : g<B := by linarith only [gg,tt,par,axis,fac,ue,Nat.zero_le n]
  have edge:=below g gp ad (raw.trans_lt (sm.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have Q : 9*g-1=value (32537189639204602910,36472996377170786403) n := by
    apply Nat.sub_eq_of_eq_add;dsimp only [value];linarith only [gg,tt,ue]
  rw [Q] at edge
  exact (double_label hp g).trans (edge.trans ((gateReturn hp n).symm.trans lo))

private theorem lowerClock {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    P (value (302,324) n) ↔ P (value (227,243) n) :=
  join hp (302,324) (227,243) 2 0 (by decide) n

private theorem atCofactor {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {u a b : ℕ} (loc : 256*a+147=3^36*u) (line : 1024*b=3^34*u+69) :
    P (9*a+5) ↔ P (243*b-16) := by
  have bp : 0<b := by clear * -line;omega
  obtain ⟨n,bn⟩:=Nat.exists_eq_succ_of_ne_zero bp.ne'
  have aa : 9*a+5=302+324*n := by linarith only [loc,line,bn]
  have bb : 243*b-16=227+243*n := by rw [bn];clear * -n;omega
  rw [aa,bb]
  exact lowerClock hp n

/-- The original hard comparison at height forty-eight reduces to two cofactor
branches. Both ask for the same positive affine label. -/
theorem reduced {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c Y u : ℕ}
    (phy : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (axis : 65536*Y=3^36*v+18745) (fac : Y=2^48*u)
    (phase : (3^48*u)%4=3) (below : TriplingAgreementBelowWith W P B) :
    (P B↔P (9*B-1)) ↔ ∀ b : ℕ, 1024*b=3^34*u+69 →
      (b%8=7 ∨ 2^41∣243*b-14) → (P (243*b-16)↔P 1) := by
  have main:=TriplingLowerFirstHeightFortyEightOdd.reduced hp hw phy par cv axis fac phase below
  constructor
  · intro ok b eq _
    have bp : 0<b := by clear * -eq;omega
    let a:=36*b-3
    have ae : a+3=36*b := by dsimp only [a];clear * -bp;omega
    have loc : 256*a+147=3^36*u := by linarith only [ae,eq]
    have ar : a%4=1 := by clear * -ae;omega
    exact (atCofactor hp loc eq).symm.trans (main.mp ok a loc ar)
  · intro need
    apply main.mpr
    intro a loc ar
    have ul : 256*(a+3)=3^36*u+621 := by linarith only [loc]
    have am : (a+3)%4=0 := by clear * -ar;omega
    have ur : u%1024=803 := physicalResidue (M:=1024) (R:=803) ul am
      (by decide) (by decide) (by decide) (by decide)
    have rem : (3^34*u+69)%1024=0 := by rw [Nat.add_mod,Nat.mul_mod,ur];norm_num
    obtain ⟨b,line⟩:=Nat.dvd_of_mod_eq_zero rem
    have eq : 1024*b=3^34*u+69 := line.symm
    have hit:=atCofactor hp loc eq
    have fromHi (h : P (512*b-37)↔P 1) : P (9*a+5)↔P 1 := main.mp (fromUpper hp hw phy par axis fac eq h below) a loc ar
    by_cases pending : b%8=7 ∨ 2^41∣243*b-14
    · exact hit.trans (need b eq pending)
    by_cases deep : 4∣b
    · obtain ⟨t,bt⟩:=deep
      have guard : 4096∣3^34*u+69 := ⟨t,by rw [line,bt];ring⟩
      exact main.mp (TriplingLowerFirstHeightFortyEightDoubling.paid hp hw phy par cv axis fac phase guard below) a loc ar
    by_cases b1 : b%4=1
    · exact fromHi (h4one hp hw par axis fac eq (physicalResidue eq b1 (by decide) (by decide) (by decide) (by decide)) below)
    by_cases b3 : b%8=3
    · exact fromHi (h4three hp hw par axis fac eq (physicalResidue eq b3 (by decide) (by decide) (by decide) (by decide)) below)
    have not7 : b%8≠7 := fun h=>pending (Or.inl h)
    have nb : ¬b%4=0 := fun h=>deep (Nat.dvd_of_mod_eq_zero h)
    have be : Even b := Nat.even_iff.mpr (by clear * -not7 nb b1 b3;omega)
    obtain ⟨t,bt⟩:=be
    have tt : 2048*t=3^34*u+69 := by linarith only [eq,bt]
    by_cases b6 : b%8=6
    · exact fromHi (h5short hp hw par axis fac eq (physicalResidue eq b6 (by decide) (by decide) (by decide) (by decide)) below)
    have tm : t%4=1 := by clear * -bt nb b6;omega
    let g:=243*t-8
    have gg : g+8=243*t := by dsimp only [g];clear * -tm;omega
    have gl : 2048*g=3^39*u+383 := by linarith only [tt,gg]
    by_cases bad17 : g%1099511627776=1099511627759
    · exact fromHi (minusSeventeen hp hw par axis fac eq (physicalResidue gl bad17 (by decide) (by decide) (by decide) (by decide)) below)
    by_cases bad13 : g%8192=2031
    · exact fromHi (binaryShort hp hw par axis fac eq (physicalResidue gl bad13 (by decide) (by decide) (by decide) (by decide)) below)
    by_cases bad18 : g%262144=194543
    · exact fromHi (binaryLong hp hw par axis fac eq (physicalResidue gl bad18 (by decide) (by decide) (by decide) (by decide)) below)
    have m1 : g%1099511627776≠1099511627775 := by
      intro bad;apply pending;right
      refine ⟨g/1099511627776+1,?_⟩
      have add:=Nat.mod_add_div g 1099511627776
      rw [bad] at add
      clear * -add gg bt;omega
    have raw := price hw (show g%4=3 by clear * -tm gg;omega) (show g%243=235 by clear * -gg;omega) m1 bad17 bad13 bad18
    apply hit.trans
    rw [show 243*b-16=2*g by clear * -gg bt;omega]
    exact fromGate hp hw par axis fac tt gg raw below

#print axioms reduced
end CollatzConjecture.TriplingLowerFirstHeightFortyEightTwoBranches
