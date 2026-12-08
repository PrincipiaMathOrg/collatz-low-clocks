import Collatz.Community.Ledger.TriplingLowerFirstShortCrest
import Collatz.Community.Ledger.TriplingLowerFirstShortTwoQuarter
import Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich

/-! Physical height forty-two reduces to four cofactor classes modulo 512.
The words use the six affine operations of the original-budget interval route. -/

namespace CollatzConjecture.TriplingLowerFirstHeightFortyTwo
open TriplingAffineRoute
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
open private physicalLabels from Collatz.Community.Ledger.TriplingLowerFirstShortTwoQuarter
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private linear walk_label follow from Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute
open private terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

private structure Row where
  modulus : ℕ
  residue : ℕ
  index : Form
  v : Form
  c : Form
  b : Form

private def minus (k d : ℕ) (f : Form) : Form := (k*f.1-d,k*f.2)
private theorem minusValue (k d : ℕ) (f : Form) (n : ℕ) (p : d≤k*f.1) :
    value (minus k d f) n=k*value f n-d := by
  dsimp only [value,minus]
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

private inductive Seed where
  | lower | upper | big | parent | interval (f : Form)
private def Seed.form (d : Row) : Seed → Form
  | .lower => minus 18 5 d.c
  | .upper => minus 18 1 d.c
  | .big => minus (81*2^40) 17 d.v
  | .parent => d.b
  | .interval f => f
private def Seed.funded : Seed → Bool
  | .lower | .interval _ => true
  | _ => false
private def Seed.allowed (d : Row) : Seed → Bool
  | .interval f => decide (0<f.1 ∧ 38*f.1<d.b.1 ∧ 38*f.2≤d.b.2)
  | _ => true

private structure Inputs (P : ℕ→Prop) (r : Row) (n : ℕ) : Prop where
  lower : P (value (Seed.lower.form r) n) ↔ P 1
  upper : ¬(P (value (Seed.upper.form r) n) ↔ P 1)
  big : ¬(P (value (Seed.big.form r) n) ↔ P 1)
  parent : ¬(P (value r.b n) ↔ P 1)

private abbrev Walk := Seed × List ℕ
private def afford (b f : Form) := light f && decide (f.1<b.1 ∧ f.2≤b.2)
private def verified (r : Row) (w : Walk) (y : Form) : Bool :=
  w.1.allowed r && decide (follow (afford r.b) (w.1.form r) w.2=some y)

private theorem transfer {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {r : Row} {n : ℕ}
    (below : TriplingAgreementBelowWith W P (value r.b n)) (input : Inputs P r n)
    {w : Walk} {y : Form} (test : verified r w y=true) :
    (P (value y n)↔P 1) ↔ w.1.funded=true := by
  obtain ⟨valid,ok⟩:=Bool.and_eq_true_iff.mp test
  have path:=walk_label hp (k:=n) (afford:=afford r.b) (fun f p ad pass=>by
    obtain ⟨li,ab⟩:=Bool.and_eq_true_iff.mp pass
    obtain ⟨a,b⟩:=of_decide_eq_true ab
    have le : value f n<value r.b n := Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right n b)
    exact below _ p ad ((light_sound hw li n).trans_lt
      (le.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))) w.2 (w.1.form r) y (of_decide_eq_true ok)
  have seed : (P (value (w.1.form r) n) ↔ P 1) ↔ w.1.funded=true := by
    cases e : w.1 with
    | lower => exact ⟨fun _=>rfl, fun _=>input.lower⟩
    | upper => exact ⟨fun h=>False.elim (input.upper h), by simp [Seed.funded]⟩
    | big => exact ⟨fun h=>False.elim (input.big h), by simp [Seed.funded]⟩
    | parent => exact ⟨fun h=>False.elim (input.parent h), by simp [Seed.funded]⟩
    | interval f => rw [e] at valid; exact ⟨fun _=>rfl,fun _=>terminal hp hw r.b f (of_decide_eq_true valid) n below⟩
  exact ⟨fun h=>seed.mp (path.trans h),fun h=>path.symm.trans (seed.mpr h)⟩

private inductive Certificate where
  | direct (y : Form) (a b : Walk)
  | sandwich (z : Form) (a b c : Walk)
private def checked (r : Row) : Certificate → Bool
  | .direct y a b => decide (a.1.funded≠b.1.funded) && verified r a y && verified r b y
  | .sandwich z a b c => decide (0<z.1 ∧ a.1.funded≠b.1.funded ∧ c.1.funded≠b.1.funded) &&
      verified r a (minus 1 1 z) && verified r b (minus 3 1 z) && verified r c (minus 9 1 z)

private theorem different {a b : Bool} {A B D : Prop} (ab : a≠b)
    (x : (A↔D) ↔ a=true) (y : (B↔D) ↔ b=true) (eq : A↔B) : False := by
  have hh : (a=true) ↔ (b=true) := ⟨fun h=> y.mp (eq.symm.trans (x.mpr h)),fun h=>x.mp (eq.trans (y.mpr h))⟩
  cases a <;> cases b <;> simp_all
private theorem verifiedConflict {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {r : Row} {n : ℕ}
    (below : TriplingAgreementBelowWith W P (value r.b n)) (input : Inputs P r n)
    (certificate : Certificate) (pass : checked r certificate=true) : False := by
  cases certificate with
  | direct y a b =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at pass
    exact different pass.1.1 (transfer hp hw below input pass.1.2) (transfer hp hw below input pass.2) Iff.rfl
  | sandwich z a b c =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨⟨⟨zp,ab,cb⟩,ta⟩,tb⟩,tc⟩:=pass
    have h₁:=transfer hp hw below input ta
    have h₂:=transfer hp hw below input tb
    have h₃:=transfer hp hw below input tc
    rw [minusValue 1 1 z n (by clear * -zp;omega),one_mul] at h₁
    rw [minusValue 3 1 z n (by clear * -zp;omega)] at h₂
    rw [minusValue 9 1 z n (by clear * -zp;omega)] at h₃
    obtain l|l:=TriplingLowerFirstHeightOneSandwich.neighbors hp (Nat.lt_of_lt_of_le zp (Nat.le_add_right _ (z.2*n)))
    · exact different ab h₁ h₂ l
    · exact different cb h₃ h₂ l

private def geom (d : Row) : Prop :=
  let a:=35115900835240415623320427
  let period:=2^56*d.modulus
  2^56*d.residue≤a ∧ d.index.2=period ∧ d.index.1<period ∧
  period.gcd (3^54)=1 ∧ (3^54*d.index.1+(a-2^56*d.residue))%period=0 ∧
  d.v.1=935833603+1549681956*d.index.1 ∧ d.v.2=1549681956*d.index.2 ∧
  2^51*d.v.1=81*d.b.1+509 ∧ 2^51*d.v.2=81*d.b.2 ∧
  512*d.c.1=3^31*d.v.1+35 ∧ 512*d.c.2=3^31*d.v.2 ∧ 5≤18*d.c.1 ∧ 17≤81*2^40*d.v.1

private instance (d : Row) : Decidable (geom d) := by unfold geom;infer_instance
private theorem crtLine {a k d b u r m t c M : ℕ} (base : a*k+d=b*u)
    (rep : u=r+m*t) (offset : d=b*r+c) (period : b*m=M) : a*k+c=M*t := by
  rw [offset,rep,Nat.mul_add,←Nat.mul_assoc b m,period] at base
  omega

private theorem discharge {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B u c : ℕ} {d : Row} (cert : Certificate)
    (g : geom d) (ck : checked d cert=true)
    (base : 3^54*k+35115900835240415623320427=2^56*u)
    (phys : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (ur : u%d.modulus=d.residue)
    (below : TriplingAgreementBelowWith W P B)
    (lo : P (18*c-5)↔P 1) (hi : ¬(P (18*c-1)↔P 1))
    (bi : ¬(P (81*(2^40*v)-17)↔P 1)) (no : ¬(P B↔P 1)) : False := by
  obtain ⟨bound,per,lt,co,rest,v0,vs,b0,bs,c0,cs,cp,vp⟩:=g
  have rep : u=d.residue+d.modulus*(u/d.modulus) := by rw [←ur];exact (Nat.mod_add_div _ _).symm
  have off : 35115900835240415623320427=2^56*d.residue+(35115900835240415623320427-2^56*d.residue) := by clear * -bound; omega
  have eq:=crtLine base rep off rfl
  have kr:=(residue co eq rest).trans (Nat.mod_eq_of_lt lt)
  let n:=k/d.index.2
  have kk : k=value d.index n := by dsimp only [value,n];rw [per,←kr];exact (Nat.mod_add_div _ _).symm
  have vv : v=value d.v n := by
    rw [phys,kk];dsimp only [value];rw [v0,vs,Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
  have bcal:=linear n d.v.1 d.v.2 d.b.1 d.b.2 (2^51) 81 0 509 (by simpa using b0) bs
  have ccal:=linear n d.c.1 d.c.2 d.v.1 d.v.2 512 (3^31) 0 35 (by simpa using c0) cs
  have bb : B=value d.b n := by change 2^51*value d.v n+0=81*value d.b n+509 at bcal;rw [←vv] at bcal;clear * -bcal par;omega
  have cc : c=value d.c n := by change 512*value d.c n+0=3^31*value d.v n+35 at ccal;rw [←vv] at ccal;clear * -ccal cv;omega
  apply verifiedConflict hp hw (bb ▸ below) (r:=d) (n:=n) _ cert ck
  constructor
  · change P (value (minus 18 5 d.c) n) ↔ P 1;rw [minusValue _ _ _ _ cp,←cc];exact lo
  · change ¬(P (value (minus 18 1 d.c) n) ↔ P 1);rw [minusValue _ _ _ _ (by clear * -cp;omega),←cc];exact hi
  · change ¬(P (value (minus (81*2^40) 17 d.v) n) ↔ P 1);rw [minusValue _ _ _ _ vp,←vv,Nat.mul_assoc];exact bi
  · rw [←bb];exact no


set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
private def row0 : Row := ⟨8,7,(127747548924371805,576460752303423488),(197968071491326195779484183,893330826186800816380182528),(238827365378575538841059495615024733028,1077708369953018747524186133942048391168),(5503511932096249183105335376806885881875,24834594913169465967604879497273513345024)⟩
private def cert0 : Certificate := .sandwich (2653189246485051123400164746518031187353,11972515182562019788602740026717047105681) (.lower,[2,2,1,1,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,4,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,1,1,1]) (.upper,[2,2,2,1,2,1,4,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,1,1]) (.interval (110693072866428100468401827687170047,499502437398116217896227322669826048),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2])
private theorem check0 : geom row0 ∧ checked row0 cert0=true := by decide

private def row1 : Row := ⟨32,3,(415977925076083549,2305843009213693952),(644633484584726603969575447,3573323304747203265520730112),(777681550355084912603152562586048928612,4310833479812074990096744535768193564672),(17920809388680982166907775125443642554387,99338379652677863870419517989094053380096)⟩
private def cert1 : Certificate := .direct (19438755384973637289828453209722248165434,107752636643058178097424660240453423951129) (.big,[2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,1,2,1,2,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,2,2,1,1]) (.lower,[2,2,1,1,1,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,4,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,1,1,2,1,2])
private theorem check1 : geom row1 ∧ checked row1 cert1=true := by decide

private def row2 : Row := ⟨32,11,(992438677379507037,2305843009213693952),(1537964310771527420349757975,3573323304747203265520730112),(1855389920308103660127338696528097319780,4310833479812074990096744535768193564672),(42755404301850448134512654622717155899411,99338379652677863870419517989094053380096)⟩
private def cert2 : Certificate := .sandwich (15458971515246060604728206089945201384406,35917545547686059365808220080151141317043) (.interval (880585450458728885568248639172514938879,2045961983582684028502947113655607492608),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,0,3,3,3,0,4,2,1,1,2,2,1,1,2,1,2,2,1,2,0,0,3,0,0,0,0,3,0,3,3,5,1,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,1,2,2,1]) (.upper,[2,2,2,1,2,1,4,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,1,2,1,1]) (.interval (859946728963602427312742811691909119,1998009749592464871584909290679304192),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,2])
private theorem check2 : geom row2 ∧ checked row2 cert2=true := by decide

private def row3 : Row := ⟨64,51,(1568899429682930525,4611686018427387904),(2431295136958328236729940503,7146646609494406531041460224),(2933098290261122407651524830470145710948,8621666959624149980193489071536387129344),(67589999215019914102117534119990669244435,198676759305355727740839035978188106760192)⟩
private def cert3 : Certificate := .direct (525995587156376457739086107854293971904955028879,1546132562196033993109383389296863818106322566003) (.upper,[2,2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,2]) (.interval (10442333100159860691588440444410789887,30694613463847759145751880482164834304),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,2,1,1,1,2,1,1,2,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,1,2,1,1,1,2,0,0,3,3,0,0,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,0,0,3,5,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,2])
private theorem check3 : geom row3 ∧ checked row3 cert3=true := by decide

private def row4 : Row := ⟨64,59,(2145360181986354013,4611686018427387904),(3324625963145129053110123031,7146646609494406531041460224),(4010806660214141155175710964412194102116,8621666959624149980193489071536387129344),(92424594128189380069722413617264182589459,198676759305355727740839035978188106760192)⟩
private def cert4 : Certificate := .sandwich (100253232867267270862896948390062316128782,215505273286116356194849320480906847902258) (.interval (14279159783140830584807425504681394175,30694613463847759145751880482164834304),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,2,1,1,1,2,1,1,2,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,1,2,1,2,1,1,3]) (.upper,[2,2,2,1,2,1,4,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,1,2,1,2]) (.interval (7435806415039339452420789828126244863,15984077996739718972679274325434433536),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,2])
private theorem check4 : geom row4 ∧ checked row4 cert4=true := by decide

private def row5 : Row := ⟨128,27,(9062889209627435869,9223372036854775808),(14044595877386738849672313367,14293293218988813062082920448),(16943307099650366125465944571716774796132,17243333919248299960386978143072774258688),(390439733086222971680980967584546342729747,397353518610711455481678071956376213520384)⟩
private def cert5 : Certificate := .direct (506410166787488616090305685910282946054621533106,515377520732011331036461129765621272702107522001) (.upper,[2,2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,1,2]) (.interval (31411923410148917911439701316277895167,31968155993479437945358548650868867072),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,2,1,1,3,0,3,0,3,0,0,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,0,0,3,5,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,1,2])
private theorem check5 : geom row5 ∧ checked row5 cert5=true := by decide

private def row6 : Row := ⟨128,91,(4451203191200047965,9223372036854775808),(6897949267892332318630853143,14293293218988813062082920448),(8321640140026216145272455500180387666788,17243333919248299960386978143072774258688),(191762973780867243940141931606358235969555,397353518610711455481678071956376213520384)⟩
private def cert6 : Certificate := .sandwich (52001467377581362240080402157628935019978,107752636643058178097424660240453423951129) (.interval (3949528425832754928322669309655926177791,8183847934330736114011788454622429970432),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,0,3,3,3,0,4,2,1,1,2,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,1,2,1,1,2,2,1]) (.upper,[2,2,2,1,2,1,4,2,1,1,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,1,1,2,1,2,1,1]) (.interval (3856961353352299734690106747710865407,7992038998369859486339637162717216768),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,2,2])
private theorem check6 : geom row6 ∧ checked row6 cert6=true := by decide

private def row7 : Row := ⟨256,147,(3874742438896624477,18446744073709551616),(6004618441705531502250670615,28586586437977626124165840896),(7243931770073197397748269366238339275620,34486667838496599920773956286145548517376),(166928378867697777972537052109084722624531,794707037221422910963356143912752427040768)⟩
private def cert7 : Certificate := .direct (108255155687866121191148150208560490079843025990,515377520732011331036461129765621272702107522001) (.upper,[2,2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,1,1,1]) (.interval (53719342655266936268702070800656629759,255745247947835503562868389206950936576),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,1,1,1,3,0,3,0,3,3,0,0,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,0,0,3,5,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,1,1,1])
private theorem check7 : geom row7 ∧ checked row7 cert7=true := by decide

private def row8 : Row := ⟨512,83,(36156544567888339805,36893488147419103232),(56031144708166377219540892183,57173172875955252248331681792),(67595600487442247259102692866993049181028,68973335676993199841547912572291097034752),(1557665694005187872158410303956401469945875,1589414074442845821926712287825504854081536)⟩
private def cert8 : Certificate := .direct (13637238529079960331816894218528369183665171058141,13915193059764305937984450503671774362956903094027) (.upper,[2,2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,1,2,2,2]) (.interval (501273526563979067503721751912820768767,511490495895671007125736778413901873152),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,1,1,1,2,1,1,3,0,3,3,0,3,3,0,0,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,3,0,3,0,0,3,5,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,1,2,2,2])
private theorem check8 : geom row8 ∧ checked row8 cert8=true := by decide

private def row9 : Row := ⟨512,19,(31544858549460951901,36893488147419103232),(48884498098671970688499431959,57173172875955252248331681792),(58973933527818097278909203795456662051684,68973335676993199841547912572291097034752),(1358988934699832144417571267978213363185683,1589414074442845821926712287825504854081536)⟩
private def cert9 : Certificate := .sandwich (276393628137423570300949006210470650907314,323257909929174534292273980721360271853387) (.interval (6997395433232323065808074473777328553983,8183847934330736114011788454622429970432),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,0,3,0,0,3,3,4,1,2,1,1,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,1,1,2,2,2,1,2,2,1]) (.parent,[2,2,1,1,2,2,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,1,1,2,1,1,2,1,1,2,2,1,2,2,2,2,1,2,1,1,2,1,1,1,2,2,2,1,1,2,1,2,1,2,1,2,2,2,1,2,2,1,1,2,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1]) (.interval (52489330153792573784743915894620553215,61389226927695518291503760964329668608),[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,1,1,2,1,2,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,1,2,2,2,1,1,1,2,2,2,2,2,1,2,1,2,1,1,1,1])
private theorem check9 : geom row9 ∧ checked row9 cert9=true := by decide

/-- The hard sign at height forty-two is discharged outside four cofactor classes. -/
theorem agreement {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B Y u : ℕ}
    (phys : v=935833603+1549681956*k) (par : 2048*(2^40*v)=81*B+509)
    (axis : 65536*Y=3^36*v+18745) (fac : Y=2^42*u)
    (hard : (3^42*u)%4=3) (scope : u%512 ∉ ([211,275,339,467] : List ℕ))
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  have base : 3^54*k+35115900835240415623320427=2^56*u := by linarith only [phys,axis,fac]
  have ee : 243*(3^31*v+35)+10240=65536*Y := by linarith only [axis]
  have dv : 512 ∣ 243*(3^31*v+35) := by
    refine ⟨128*Y-20,?_⟩
    clear * -ee
    omega
  obtain ⟨c,cc⟩:=(by decide : Nat.Coprime 512 243).dvd_of_dvd_mul_left dv
  have cv:=cc.symm
  by_contra missing
  obtain ⟨_,_,lo,_,_,prior⟩:=TriplingLowerFirstSmallGap.transfer hp hw phys par cv below
  have hi : ¬(P (18*c-1)↔P 1) := fun h=>missing (prior.mpr (lo.trans h.symm))
  have tr : (2^40*v)%729=1 := by rw [phys,Nat.mul_add,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (2^40*1549681956)];norm_num
  have big : ¬(P (81*(2^40*v)-17)↔P 1) :=
    fun h=>missing ((geometry hp hw tr (show 16∣2^40*v from ⟨2^36*v,by ring⟩) par (le_refl _) below).mpr h)
  have no : ¬(P B↔P 1) := fun h=>missing (h.trans ((physicalLabels hp hw phys par below).2.symm))
  have ur : u%4=3 := by rw [Nat.mul_mod] at hard;norm_num at hard;exact hard
  have table : ∀ e : Fin 512, e.val%4=3 → e.val ∉ ([211,275,339,467] : List ℕ) →
      e.val%8=7 ∨ e.val%32=3 ∨ e.val%32=11 ∨ e.val%64=51 ∨ e.val%64=59 ∨ e.val%128=27 ∨ e.val%128=91 ∨ e.val%256=147 ∨ e.val=83 ∨ e.val=19 := by decide
  have cases:=table ⟨u%512,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd _ (by decide : 4∣512), Nat.mod_mod_of_dvd _ (by decide : 8∣512),
    Nat.mod_mod_of_dvd _ (by decide : 32∣512), Nat.mod_mod_of_dvd _ (by decide : 64∣512),
    Nat.mod_mod_of_dvd _ (by decide : 128∣512),Nat.mod_mod_of_dvd _ (by decide : 256∣512)] at cases
  rcases cases ur scope with h|h|h|h|h|h|h|h|h|h
  · exact discharge hp hw cert0 check0.1 check0.2 base phys par cv h below lo hi big no
  · exact discharge hp hw cert1 check1.1 check1.2 base phys par cv h below lo hi big no
  · exact discharge hp hw cert2 check2.1 check2.2 base phys par cv h below lo hi big no
  · exact discharge hp hw cert3 check3.1 check3.2 base phys par cv h below lo hi big no
  · exact discharge hp hw cert4 check4.1 check4.2 base phys par cv h below lo hi big no
  · exact discharge hp hw cert5 check5.1 check5.2 base phys par cv h below lo hi big no
  · exact discharge hp hw cert6 check6.1 check6.2 base phys par cv h below lo hi big no
  · exact discharge hp hw cert7 check7.1 check7.2 base phys par cv h below lo hi big no
  · exact discharge hp hw cert8 check8.1 check8.2 base phys par cv h below lo hi big no
  · exact discharge hp hw cert9 check9.1 check9.2 base phys par cv h below lo hi big no

#print axioms agreement
end CollatzConjecture.TriplingLowerFirstHeightFortyTwo
