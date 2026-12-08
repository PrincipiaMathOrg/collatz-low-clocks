import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich
import Collatz.Community.Ledger.TriplingLowerFirstMinusFiveDonor

namespace CollatzConjecture.TriplingLowerFirstHeightFiftyTwo
open TriplingAffineRoute
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest

private abbrev row3_b : Form := (132780810862089762267080342800333641775123,25430625191085533150827396605208077665304576)
private abbrev row3_qB : Form := (1195027297758807860403723085203002775976106,228875626719769798357446569446872698987741184)
private abbrev row3_cof : Form := (4776288555698680379727919639,914770766015284035973306908672)
private abbrev row3_yp : Form := (10938953992322145145596177843691636916224,2095065071188668445187017844383342072430592)
private abbrev row3_g : Form := (65633723953932870873577067062149821497330,12570390427132010671122107066300052434583552)
private abbrev row3_upg : Form := (590703515585395837862193603559348393475969,113133513844188096040098963596700471911251968)
private abbrev row3_don : Form := (2734738498080536286399044460922909229032,523766267797167111296754461095835518107648)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem paid3 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B Y u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (axis : 65536*Y=3^36*v+18745)
    (fac : Y=2^52*u) (row : u%8=3)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have formu : u=3+8*(u/8) := by rw [←row]; exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35115679474311531108701035=590295810358705651712*(u/8) := by
    linarith only [physical,axis,fac,formu]
  have kr : k%590295810358705651712=3082108904479417181 := residue (r:=3082108904479417181) (by decide) lin (by decide)
  let i:=k/590295810358705651712
  have kk : k=3082108904479417181+590295810358705651712*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value row3_b i := by dsimp only [row3_b,value];linarith only [physical,parent,kk]
  have budget : TriplingAgreementBelowWith W P (value row3_b i) := bb ▸ below
  have left := (join hp row3_b row3_g 122 56 (by decide) i).trans
    ((buy hw row3_b row3_g (by decide) i budget).trans
    ((join hp row3_upg row3_don 18 15 (by decide) i).trans (terminal hp hw row3_b row3_don (by decide) i budget)))
  have right := (join hp row3_qB row3_cof 51 0 (by decide) i).trans (terminal hp hw row3_b row3_cof (by decide) i budget)
  have br : 9*B-1=value row3_qB i := by dsimp only [row3_b,row3_qB,value] at bb ⊢;clear * -bb;omega
  rw [br,bb];exact left.trans right.symm

private abbrev row15_b : Form := (38278718597490389488508175250612450139731987,50861250382171066301654793210416155330609152)
private abbrev row15_qB : Form := (344508467377413505396573577255512051257587882,457751253439539596714893138893745397975482368)
private abbrev row15_cof : Form := (1376932437578624734339688282647,1829541532030568071946613817344)
private abbrev row15_yp : Form := (3153536560775324812926122944418704745562112,4190130142377336890374035688766684144861184)
private abbrev row15_h : Form := (29900198502166042670706943473006978328292615,39728641349948083108731597641639671892017152)
private abbrev row15_g : Form := (37842438729303897755113475333024456946745342,50281561708528042684488428265200209738334208)
private abbrev row15_upg : Form := (340581948563735079796021277997220112520708077,452534055376752384160395854386801887645007872)
private abbrev row15_mon : Form := (12614146243101299251704491777674818982248443,16760520569509347561496142755066736579444736)
private abbrev row15_a : Form := (19706274944574995236260994131824389257798278,26183890704263137277674192438430182020124347)
private abbrev row15_mid : Form := (59118824833724985708782982395473167773394836,78551672112789411833022577315290546060373041)
private abbrev row15_rhs : Form := (177356474501174957126348947186419503320184510,235655016338368235499067731945871638181119123)
private abbrev row15_don : Form := (96238298363504785550723966809652854783,127872623973917751781434194603475468288)
private abbrev row15_cen : Form := (19706274944574995236260994131824389257798279,26183890704263137277674192438430182020124347)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
private theorem paid15 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c Y u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (axis : 65536*Y=3^36*v+18745)
    (fac : Y=2^52*u) (row : u%16=15)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have formu : u=15+16*(u/16) := by rw [←row]; exact (Nat.mod_add_div _ _).symm
  have lin : 58149737003040059690390169*k+35114794030595993050223467=1180591620717411303424*(u/16) := by
    linarith only [physical,axis,fac,formu]
  have kr : k%1180591620717411303424=888525824442537894749 := residue (r:=888525824442537894749) (by decide) lin (by decide)
  let i:=k/1180591620717411303424
  have kk : k=888525824442537894749+1180591620717411303424*i := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  have bb : B=value row15_b i := by dsimp only [row15_b,value];linarith only [physical,parent,kk]
  have yy : Y=value row15_yp i := by dsimp only [row15_yp,value];linarith only [axis,physical,kk]
  have budget : TriplingAgreementBelowWith W P (value row15_b i) := bb ▸ below
  have positive : 0<v := by rw [physical];positivity
  have upos : 0<u := by clear * -row;omega
  have ph : (3^52*u)%4=3 := by rw [Nat.mul_mod,show 3^52%4=1 by decide,one_mul,Nat.mod_mod];clear * -row;omega
  have paidDon := TriplingLowerFirstMinusFiveDonor.paid hp hw positive parent axis (by decide : 2≤52) fac upos ph below
  have dm : 4*Y-5=value row15_mon i := by dsimp only [row15_mon,row15_yp,value] at yy ⊢;clear * -yy;omega
  rw [dm] at paidDon
  have pleft := (join hp row15_mon row15_a 58 0 (by decide) i).symm.trans paidDon
  have pright := (join hp row15_rhs row15_don 0 41 (by decide) i).trans (terminal hp hw row15_b row15_don (by decide) i budget)
  have cpos : 0<value row15_cen i := by dsimp [row15_cen,value];clear * -i;omega
  have lc : value row15_cen i-1=value row15_a i := by dsimp [row15_cen,row15_a,value];clear * -i;omega
  have mc : 3*value row15_cen i-1=value row15_mid i := by dsimp [row15_cen,row15_mid,value];clear * -i;omega
  have rc : 9*value row15_cen i-1=value row15_rhs i := by dsimp [row15_cen,row15_rhs,value];clear * -i;omega
  have step := TriplingLowerFirstHeightOneSandwich.neighbors hp cpos
  rw [lc,mc,rc] at step
  have middle : P (value row15_mid i)↔P 1 := step.elim (fun eqv => eqv.symm.trans pleft) (fun eqv => eqv.symm.trans pright)
  have arm := (join hp row15_h row15_g 6 0 (by decide) i).trans ((buy hw row15_b row15_g (by decide) i budget).trans
    ((join hp row15_upg row15_mid 58 0 (by decide) i).trans middle))
  have cshape : c=1661122139009224592817052415167054351571812+2207146741663782394929533202313315105112064*i := by linarith only [shape,physical,kk]
  have cc : 18*c-1=value row15_h i := by rw [cshape];dsimp [row15_h,value];clear * -i;omega
  obtain ⟨_,_,lower,_,_,base⟩ := TriplingLowerFirstSmallGap.transfer hp hw physical parent shape below
  rw [←cc] at arm
  exact base.mpr (lower.trans arm.symm)

/-- At height 52 the hard sign gives original-parent agreement for every cofactor outside seven modulo sixteen. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c Y u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (shape : 512*c=3^31*v+35) (axis : 65536*Y=3^36*v+18745)
    (fac : Y=2^52*u) (phase : (3^52*u)%4=3) (row : u%16≠7)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have ur : u%4=3 := by simpa only [Nat.mul_mod (3^52),show 3^52%4=1 by decide,one_mul,Nat.mod_mod] using phase
  by_cases h : u%8=3
  · exact paid3 hp hw physical parent axis fac h below
  · exact paid15 hp hw physical parent shape axis fac (by clear * -ur h row;omega) below

#print axioms agreement
end CollatzConjecture.TriplingLowerFirstHeightFiftyTwo
