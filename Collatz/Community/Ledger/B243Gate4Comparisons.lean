import Collatz.Community.Ledger.SignedCycleSeventhBookCover

/-! # The 150 gate-four b243_193 comparisons on the current rank (n-663c7ef1ec)

Caller `C = 39030985522+21743271936j` (gate 4 of `Row314FootRank.b243_193`) and helper
`A` = gate 11 (`304929586+169869312j`) or gate 1 (`4336775218+2415919104j`) share the
companion-six source `B = 2010034+1119744j`, whose ordinal `436+243j` is `31 mod 81`, so
outside `Selected`. Both are Foot and SixDonor, hence Kept'. C lies in the slice
`17666866 mod 28311552`; every low-donor gate and both inherited Floor charts avoid either that
slice or each listed caller progression (`not_floor`), so `joint L C = 2^65 C` there; the helper costs at most `2^65 A` and `A < C`.
For each listed progression `j = start + step*z` both straight contacts
`T^k1 C = T^k2 A`, `T^k3 (9C-1) = T^k4 (9A-1)` hold for all `z` (literal affine certificates,
template `SignedCycleSeventhBookCover`), giving `Row314CommonRank.Paid (joint L) h` with
`Explicit' h`, at every `L`.
-/

namespace CollatzConjecture.B243Gate4Comparisons
open Function
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (Gate value Avoids)
open Row314FootInterior (Receipt)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314FootRank (b243_193 Foot)
open Row314MiddleFootprints (Allowed SixDonor)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314ShieldFloor (joint Kept')
open Row314StratifiedPrice (Floor)
open private along upper_chart kept fiveLive from Collatz.Community.Ledger.SignedCycleSeventhWholeTransfer
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1300

structure Cell where
  start : ℕ
  step : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  k4 : ℕ

abbrev caller (j : ℕ) := 39030985522+21743271936*j
abbrev source (j : ℕ) := 2010034+1119744*j

def p11_0 : List Cell := [
  ⟨1690,16384,42,35,42,35⟩,
  ⟨2090,32768,42,35,43,36⟩,
  ⟨5418,32768,43,36,38,31⟩,
  ⟨11106,32768,43,36,40,33⟩,
  ⟨11290,32768,43,36,42,35⟩,
  ⟨14378,32768,43,36,42,35⟩,
  ⟨24590,32768,43,36,43,36⟩,
  ⟨27330,32768,43,36,37,30⟩,
  ⟨31770,32768,42,35,43,36⟩,
  ⟨2330,65536,43,36,44,37⟩,
  ⟨2754,65536,44,37,37,30⟩,
  ⟨13610,65536,44,37,38,31⟩,
  ⟨18626,65536,44,37,37,30⟩,
  ⟨35682,65536,44,37,40,33⟩,
  ⟨52318,65536,44,37,36,29⟩,
  ⟨60746,65536,40,33,44,37⟩,
  ⟨16962,131072,45,38,38,31⟩,
  ⟨23698,131072,45,38,39,32⟩,
  ⟨44452,131072,44,37,45,38⟩,
  ⟨46110,131072,45,38,37,30⟩,
  ⟨46746,131072,43,36,45,38⟩,
  ⟨50474,131072,45,38,38,31⟩,
  ⟨55396,131072,45,38,42,35⟩,
  ⟨55626,131072,41,34,45,38⟩,
  ⟨56362,131072,45,38,40,33⟩]

def p11_1 : List Cell := [
  ⟨59074,131072,45,38,37,30⟩,
  ⟨60836,131072,45,38,44,37⟩,
  ⟨62762,131072,45,38,38,31⟩,
  ⟨67778,131072,45,38,37,30⟩,
  ⟨71322,131072,45,38,43,36⟩,
  ⟨75870,131072,45,38,36,29⟩,
  ⟨77130,131072,40,33,45,38⟩,
  ⟨91290,131072,41,34,45,38⟩,
  ⟨92442,131072,45,38,43,36⟩,
  ⟨98146,131072,45,38,41,34⟩,
  ⟨101470,131072,45,38,36,29⟩,
  ⟨105154,131072,45,38,37,30⟩,
  ⟨114126,131072,43,36,45,38⟩,
  ⟨114218,131072,45,38,39,32⟩,
  ⟨116558,131072,45,38,45,38⟩,
  ⟨117442,131072,45,38,37,30⟩,
  ⟨117602,131072,45,38,40,33⟩,
  ⟨126334,131072,45,38,38,31⟩,
  ⟨3166,262144,46,39,36,29⟩,
  ⟨3778,262144,46,39,37,30⟩,
  ⟨16222,262144,46,39,36,29⟩,
  ⟨17706,262144,46,39,38,31⟩,
  ⟨19138,262144,46,39,37,30⟩,
  ⟨20330,262144,45,38,46,39⟩,
  ⟨27530,262144,45,38,46,39⟩]

def p11_2 : List Cell := [
  ⟨28030,262144,46,39,38,31⟩,
  ⟨44362,262144,40,33,46,39⟩,
  ⟨55874,262144,46,39,38,31⟩,
  ⟨56782,262144,44,37,46,39⟩,
  ⟨60298,262144,46,39,45,38⟩,
  ⟨72202,262144,46,39,43,36⟩,
  ⟨72386,262144,46,39,37,30⟩,
  ⟨81450,262144,46,39,39,32⟩,
  ⟨83090,262144,46,39,39,32⟩,
  ⟨84834,262144,46,39,40,33⟩,
  ⟨97346,262144,46,39,44,37⟩,
  ⟨98254,262144,46,39,42,35⟩,
  ⟨104090,262144,46,39,43,36⟩,
  ⟨104338,262144,46,39,41,34⟩,
  ⟨108638,262144,46,39,36,29⟩,
  ⟨118634,262144,46,39,45,38⟩,
  ⟨121570,262144,46,39,42,35⟩,
  ⟨126250,262144,46,39,38,31⟩,
  ⟨130914,262144,46,39,41,34⟩,
  ⟨139970,262144,46,39,37,30⟩,
  ⟨144414,262144,46,39,37,30⟩,
  ⟨145050,262144,43,36,46,39⟩,
  ⟨150858,262144,40,33,46,39⟩,
  ⟨153700,262144,46,39,42,35⟩,
  ⟨153930,262144,41,34,46,39⟩]

def p11_3 : List Cell := [
  ⟨156202,262144,46,39,46,39⟩,
  ⟨156234,262144,44,37,46,39⟩,
  ⟨156772,262144,46,39,40,33⟩,
  ⟨157378,262144,46,39,37,30⟩,
  ⟨180802,262144,46,39,38,31⟩,
  ⟨181826,262144,46,39,38,31⟩,
  ⟨183902,262144,46,39,36,29⟩,
  ⟨187538,262144,46,39,39,32⟩,
  ⟨188434,262144,46,39,42,35⟩,
  ⟨196622,262144,44,37,46,39⟩,
  ⟨212430,262144,43,36,46,39⟩,
  ⟨213006,262144,46,39,44,37⟩,
  ⟨220202,262144,46,39,40,33⟩,
  ⟨223426,262144,46,39,37,30⟩,
  ⟨223652,262144,45,38,46,39⟩,
  ⟨226398,262144,46,39,36,29⟩,
  ⟨226602,262144,46,39,38,31⟩,
  ⟨228506,262144,42,35,46,39⟩,
  ⟨231618,262144,46,39,37,30⟩,
  ⟨236386,262144,46,39,40,33⟩,
  ⟨241962,262144,46,39,38,31⟩,
  ⟨249986,262144,46,39,42,35⟩,
  ⟨253862,262144,46,39,46,39⟩,
  ⟨255130,262144,41,34,46,39⟩,
  ⟨256282,262144,46,39,43,36⟩]

/-- The listed progressions with helper gate 11. -/
def cells11 : List Cell := p11_0 ++ p11_1 ++ p11_2 ++ p11_3

def p1_0 : List Cell := [
  ⟨20570,32768,34,34,43,43⟩,
  ⟨8922,65536,34,34,44,44⟩,
  ⟨10970,65536,34,34,44,44⟩,
  ⟨16154,65536,34,34,44,44⟩,
  ⟨2522,131072,34,34,45,45⟩,
  ⟨7147,131072,45,45,44,44⟩,
  ⟨9754,131072,34,34,45,45⟩,
  ⟨16474,131072,34,34,45,45⟩,
  ⟨60122,131072,34,34,45,45⟩,
  ⟨65306,131072,34,34,45,45⟩,
  ⟨88538,131072,34,34,45,45⟩,
  ⟨105450,131072,39,39,45,45⟩,
  ⟨121835,131072,44,44,45,45⟩,
  ⟨5099,262144,46,46,44,44⟩,
  ⟨7119,262144,35,35,46,46⟩,
  ⟨12779,262144,42,42,46,46⟩,
  ⟨19226,262144,34,34,46,46⟩,
  ⟨31578,262144,34,34,46,46⟩,
  ⟨34126,262144,37,37,46,46⟩,
  ⟨49882,262144,34,34,46,46⟩,
  ⟨62850,262144,38,38,46,46⟩,
  ⟨68250,262144,34,34,46,46⟩,
  ⟨73423,262144,35,35,46,46⟩,
  ⟨73994,262144,35,35,46,46⟩,
  ⟨76890,262144,34,34,46,46⟩]

def p1_1 : List Cell := [
  ⟨90538,262144,36,36,46,46⟩,
  ⟨92890,262144,34,34,46,46⟩,
  ⟨93291,262144,41,41,46,46⟩,
  ⟨98074,262144,34,34,46,46⟩,
  ⟨108378,262144,34,34,46,46⟩,
  ⟨115202,262144,41,41,46,46⟩,
  ⟨120730,262144,34,34,46,46⟩,
  ⟨124539,262144,45,45,46,46⟩,
  ⟨127962,262144,34,34,46,46⟩,
  ⟨139584,262144,45,45,46,46⟩,
  ⟨159950,262144,40,40,46,46⟩,
  ⟨165090,262144,38,38,46,46⟩,
  ⟨166362,262144,34,34,46,46⟩,
  ⟨175706,262144,34,34,46,46⟩,
  ⟨180314,262144,34,34,46,46⟩,
  ⟨183578,262144,34,34,46,46⟩,
  ⟨198350,262144,39,39,46,46⟩,
  ⟨203754,262144,39,39,46,46⟩,
  ⟨213210,262144,34,34,46,46⟩,
  ⟨230778,262144,42,42,46,46⟩,
  ⟨239130,262144,34,34,46,46⟩,
  ⟨239386,262144,34,34,46,46⟩,
  ⟨256618,262144,37,37,46,46⟩,
  ⟨258478,262144,44,44,46,46⟩,
  ⟨258767,262144,35,35,46,46⟩]

/-- The listed progressions with helper gate 1. -/
def cells1 : List Cell := p1_0 ++ p1_1

/-! ## Off the old Floor, per listed progression

The complete slice `17666866 mod 28311552` meets twelve `Row314JointCheap` books and one
`Row314JointInterior` book, so a gate is accepted if it avoids the slice, or else avoids each
listed caller progression `caller start mod 21743271936*step`. -/

abbrev modulus : ℕ := 28311552
abbrev residue : ℕ := 17666866

def cellMods : List (ℕ × ℕ) :=
  (cells11 ++ cells1).map (fun c => (21743271936*c.step, caller c.start%(21743271936*c.step)))

private def good (a s : ℕ) : Bool :=
  decide (Avoids a s modulus residue) || cellMods.all (fun p => decide (Avoids a s p.1 p.2))

private def gateGood (g : Gate) : Bool := good g.form.constant g.form.slope

private theorem pick {a s n : ℕ} (ok : good a s=true) (phase : n%modulus=residue)
    {p : ℕ × ℕ} (mem : p∈cellMods) (cell : n%p.1=p.2) :
    ∃ M r, Avoids a s M r ∧ n%M=r := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · exact ⟨_,_,of_decide_eq_true h,phase⟩
  · exact ⟨_,_,of_decide_eq_true (List.all_eq_true.mp h p mem),cell⟩

private theorem contra {a s t n : ℕ} (ok : good a s=true) (e : n=a+s*t) (phase : n%modulus=residue)
    {p : ℕ × ℕ} (mem : p∈cellMods) (cell : n%p.1=p.2) : False := by
  obtain ⟨M,r,avoid,eq⟩ := pick ok phase mem cell
  subst e
  exact (avoids_at avoid t) eq

private theorem called_good {f gs} (book : Row314FootCallerCheap.Paired f gs) :
    gs.all gateGood=true := by
  cases book <;> decide +kernel

private theorem not_called {n : ℕ} (phase : n%modulus=residue) {p : ℕ × ℕ} (mem : p∈cellMods)
    (cell : n%p.1=p.2) : ¬Row314FootCallerCheap.Called n := by
  rintro ⟨f,gs,book,g,gm,t,_,rfl⟩
  have hit : gateGood g=true := List.all_eq_true.mp (called_good book) _ gm
  obtain ⟨M,r,avoid,eq⟩ := pick hit phase mem cell
  exact (avoids_at avoid t) eq

private theorem interior_good {rs} (book : Row314JointInterior.PathData rs) :
    rs.all (fun r : Receipt => gateGood r.gate)=true := by
  cases book <;> decide +kernel

private theorem not_interior {n : ℕ} (phase : n%modulus=residue) {p : ℕ × ℕ} (mem : p∈cellMods)
    (cell : n%p.1=p.2) : ¬Row314JointInterior.Donors n := by
  rintro ⟨rs,book,r,rm,hit⟩
  have checked : gateGood r.gate=true := List.all_eq_true.mp (interior_good book) _ rm
  obtain ⟨M,res,avoid,eq⟩ := pick checked phase mem cell
  let k := Nat.gcd r.gate.form.slope M
  have left : n%k=res%k := by
    rw [←eq,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  have right : n%k=r.gate.form.constant%k := by
    have same := congrArg (fun x : ℕ => x%k) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..),Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)] at same
    exact same
  exact avoid (right.symm.trans left)

private def virtualGood (a d : ℕ) (g : Gate) : Bool :=
  good (g.form.constant+g.form.slope*a) (g.form.slope*d)

private theorem virtual_good {gs a d} (use : Row314VirtualLocalRays.Used gs a d) :
    gs.all (virtualGood a d)=true := by
  cases use <;> decide +kernel

private theorem not_virtual {n : ℕ} (phase : n%modulus=residue) {p : ℕ × ℕ} (mem : p∈cellMods)
    (cell : n%p.1=p.2) : ¬Row314VirtualLocalRays.Donors n := by
  rintro ⟨gs,a,d,use,g,gm,t,rfl⟩
  have checked : virtualGood a d g=true := List.all_eq_true.mp (virtual_good use) _ gm
  have form : value g.form (a+d*t)=g.form.constant+g.form.slope*a+g.form.slope*d*t := by
    unfold value
    ring
  rw [form] at phase cell
  exact contra (t:=t) checked (by ring) phase mem cell

private theorem not_direct {n : ℕ} (phase : n%modulus=residue) {p : ℕ × ℕ} (mem : p∈cellMods)
    (cell : n%p.1=p.2) : ¬Row314DirectSupport.Donors n := by
  intro hit
  cases hit <;> exact contra (by decide +kernel) rfl phase mem cell

theorem not_low {n : ℕ} (phase : n%modulus=residue) {p : ℕ × ℕ} (mem : p∈cellMods)
    (cell : n%p.1=p.2) : ¬LowDonors n := by
  rintro (called|interior|direct|virtual)
  · exact not_called phase mem cell called
  · exact not_interior phase mem cell interior
  · exact not_direct phase mem cell direct
  · exact not_virtual phase mem cell virtual

theorem not_floor {n : ℕ} (phase : n%modulus=residue) {p : ℕ × ℕ} (mem : p∈cellMods)
    (cell : n%p.1=p.2) : ¬Floor LowDonors n := by
  rintro (low|⟨t,row,_⟩|⟨t,row,_⟩)
  · exact not_low phase mem cell low
  · change n=82+288*(127+288*t) at row
    exact contra (a:=36658) (s:=82944) (by decide +kernel) (by rw [row]; ring) phase mem cell
  · change n=82+288*(1007+1728*t) at row
    exact contra (a:=290098) (s:=497664) (by decide +kernel) (by rw [row]; ring) phase mem cell


private abbrev cGate : Gate := ⟨⟨39030985522,21743271936⟩,28,true⟩
private theorem cMem : cGate∈b243_193 := List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩

private theorem cFoot (j : ℕ) : Foot (caller j) := by
  refine ⟨_,.of243_193,cGate,cMem,?_⟩
  change caller j%21743271936=39030985522%21743271936
  exact Nat.add_mul_mod_self_left _ _ _

private theorem earlier (j : ℕ) : Row314ChooseSix.Earlier CheapSix (source j) := by
  have phase : (source j-946)/4608%81=31 := by unfold source; omega
  exact .inr (SignedCycleSeventhWholeTransfer.noSelected phase)

theorem caller_donor (j : ℕ) : SixDonor (caller j) :=
  ⟨source j,earlier j,⟨⟨2010034,1119744⟩,b243_193,.b243_193,cGate,cMem,j,rfl,rfl⟩⟩

private theorem named_off {v : ℕ} (phase : v%4096=3571) :
    (7+8*v)%32768≠20871 ∧ ¬Row314CompSixCuts.Six (7+8*v) ∧
      ¬Row314TwoFamilyIndependentFootprints.Checked (7+8*v) := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> omega
  intro hit
  rcases hit with cheap|splice|inside|⟨w,h,o⟩
  · have c := cheap_even cheap
    omega
  · have c := splice_even splice
    omega
  · have c := interior_even inside
    omega
  have id : w=v := by omega
  subst w
  rcases o with d|remote
  · rcases d with old|more
    · cases old <;> omega
    · cases more <;> omega
  · cases remote <;> omega

private theorem caller_charged (j L : ℕ) {p : ℕ × ℕ} (mem : p∈cellMods) (cell : caller j%p.1=p.2) :
    joint L (caller j)=2^65*caller j := by
  have five : caller j%2304=2098 := by unfold caller; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (caller j) := by
    unfold Row314OwnThreeFourFive.Raised caller
    omega
  have off : ¬(2^22:ℕ)∣3*caller j-278 := by
    rintro ⟨k,eq⟩
    unfold caller at eq
    norm_num at eq
    omega
  have noFloor : ¬Floor LowDonors (caller j) := not_floor (by unfold caller modulus residue; omega) mem cell
  have bare : Row314MiddleRaise.Promoted (fun _ => True) (caller j) :=
    ⟨five,nr,.inl (cFoot j),noFloor,trivial⟩
  rw [show joint L (caller j)=Row314ShieldFloor.price' Allowed (caller j)*caller j from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),
    Row314ShieldFloor.off (kept (cFoot j) (caller_donor j)).2,Row314MiddleRaise.old_middle bare] <;> rfl

/-! Helper gate 11 of b243_193: `A = 304929586+169869312j`, 100 listed progressions. -/
namespace H11

abbrev helper (j : ℕ) := 304929586+169869312*j

private abbrev aGate : Gate := ⟨⟨304929586,169869312⟩,21,true⟩
private theorem aMem : aGate∈b243_193 := List.mem_iff_getElem.mpr ⟨11,by decide,rfl⟩

private theorem aFoot (j : ℕ) : Foot (helper j) := by
  refine ⟨_,.of243_193,aGate,aMem,?_⟩
  change helper j%169869312=304929586%169869312
  exact Nat.add_mul_mod_self_left _ _ _

theorem helper_donor (j : ℕ) : SixDonor (helper j) :=
  ⟨source j,earlier j,⟨⟨2010034,1119744⟩,b243_193,.b243_193,aGate,aMem,j,rfl,rfl⟩⟩

private theorem helper_bounded (j L : ℕ) : joint L (helper j)≤2^65*helper j := by
  have five : helper j%2304=2098 := by unfold helper; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (helper j) := by
    unfold Row314OwnThreeFourFive.Raised helper
    omega
  have off : ¬(2^22:ℕ)∣3*helper j-278 := by
    rintro ⟨k,eq⟩
    unfold helper at eq
    norm_num at eq
    omega
  have active := kept (aFoot j) (helper_donor j)
  rw [show joint L (helper j)=Row314ShieldFloor.price' Allowed (helper j)*helper j from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),Row314ShieldFloor.off active.2,
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : helper j%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : helper j%576≠82)]
  exact Nat.mul_le_mul_right _ (Row314StratifiedPrice.at_middle grade five nr active.1 (.inl (aFoot j)))

/-- The current-rank comparison at every index where caller gate 4 and helper gate 11
have both straight contacts. -/
theorem paid_of_contacts (j L : ℕ) {p : ℕ × ℕ} (mem : p∈cellMods) (cell : caller j%p.1=p.2)
    (left : Row314SmallerTransfers.Meets (caller j) (helper j))
    (right : Row314SmallerTransfers.Meets (9*caller j-1) (9*helper j-1)) :
    ∃ h, caller j=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  let v := (caller j-2098)/2304
  have form : caller j=82+288*(7+8*v) := by unfold v caller; omega
  have phase : v%4096=3571 := by unfold v caller; omega
  have off := named_off phase
  have protectedC := kept (cFoot j) (caller_donor j)
  have pos : 0<helper j := by unfold helper; omega
  have unit : helper j%9=1 := by unfold helper; omega
  have size : helper j<caller j := by unfold helper caller; omega
  refine ⟨7+8*v,form,⟨Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩,?_⟩
  · change Kept' (82+288*(7+8*v))
    rwa [←form]
  rw [form] at left right
  refine Or.inr (Or.inr (Or.inl ⟨helper j,pos,unit,?_,left,right⟩))
  change _<joint L (82+288*(7+8*v))
  rw [←form,caller_charged j L mem cell]
  exact (helper_bounded j L).trans_lt (Nat.mul_lt_mul_of_pos_left size (by decide))

private def correct (c : Cell) : Prop :=
  2^c.k1∣21743271936*c.step ∧ 2^c.k2∣169869312*c.step ∧
  2^c.k3∣9*21743271936*c.step ∧ 2^c.k4∣9*169869312*c.step ∧
  shortcutStep^[c.k1] (caller c.start)=shortcutStep^[c.k2] (helper c.start) ∧
  shortcutSlope c.k1 (caller c.start)*((21743271936*c.step)/2^c.k1)=
    shortcutSlope c.k2 (helper c.start)*((169869312*c.step)/2^c.k2) ∧
  shortcutStep^[c.k3] (9*caller c.start-1)=shortcutStep^[c.k4] (9*helper c.start-1) ∧
  shortcutSlope c.k3 (9*caller c.start-1)*((9*21743271936*c.step)/2^c.k3)=
    shortcutSlope c.k4 (9*helper c.start-1)*((9*169869312*c.step)/2^c.k4)

private instance (c : Cell) : Decidable (correct c) := by unfold correct; infer_instance

private theorem paid_of_cell (c : Cell)
    (mem : (21743271936*c.step,caller c.start%(21743271936*c.step))∈cellMods)
    (verified : correct c) (z L : ℕ) :
    ∃ h, caller (c.start+c.step*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h := by
  obtain ⟨lc,la,uc,ua,left,ls,right,rs⟩ := verified
  have cc : caller (c.start+c.step*z)=caller c.start+(21743271936*c.step)*z := by unfold caller; ring
  have aa : helper (c.start+c.step*z)=helper c.start+(169869312*c.step)*z := by unfold helper; ring
  apply paid_of_contacts _ L mem (by rw [cc]; exact Nat.add_mul_mod_self_left _ _ _)
  · refine ⟨c.k1,c.k2,?_⟩
    rw [cc,aa,along _ _ _ _ lc,along _ _ _ _ la,left,ls]
  have cPos : 0<caller c.start := by unfold caller; omega
  have aPos : 0<helper c.start := by unfold helper; omega
  have cu : 9*caller (c.start+c.step*z)-1=
      (9*caller c.start-1)+(9*21743271936*c.step)*z := by
    rw [cc]
    simpa only [Nat.mul_assoc] using upper_chart (caller c.start) (21743271936*c.step) z cPos
  have au : 9*helper (c.start+c.step*z)-1=
      (9*helper c.start-1)+(9*169869312*c.step)*z := by
    rw [aa]
    simpa only [Nat.mul_assoc] using upper_chart (helper c.start) (169869312*c.step) z aPos
  refine ⟨c.k3,c.k4,?_⟩
  rw [cu,au,along _ _ _ _ uc,along _ _ _ _ ua,right,rs]

private theorem checked0 : p11_0.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked1 : p11_1.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked2 : p11_2.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked3 : p11_3.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem cells_checked : cells11.all (fun c => decide (correct c)) = true := by
  simp only [cells11,List.all_append,checked0,checked1,checked2,checked3,Bool.and_self]

theorem paid_of_listed (c : Cell) (inList : c∈cells11) (z L : ℕ) :
    ∃ h, caller (c.start+c.step*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h :=
  paid_of_cell c (List.mem_map.mpr ⟨c,List.mem_append_left _ inList,rfl⟩) (of_decide_eq_true (List.all_eq_true.mp cells_checked _ inList)) z L


#print axioms paid_of_listed
end H11

/-! Helper gate 1 of b243_193: `A = 4336775218+2415919104j`, 50 listed progressions. -/
namespace H1

abbrev helper (j : ℕ) := 4336775218+2415919104*j

private abbrev aGate : Gate := ⟨⟨4336775218,2415919104⟩,28,true⟩
private theorem aMem : aGate∈b243_193 := List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩

private theorem aFoot (j : ℕ) : Foot (helper j) := by
  refine ⟨_,.of243_193,aGate,aMem,?_⟩
  change helper j%2415919104=4336775218%2415919104
  exact Nat.add_mul_mod_self_left _ _ _

theorem helper_donor (j : ℕ) : SixDonor (helper j) :=
  ⟨source j,earlier j,⟨⟨2010034,1119744⟩,b243_193,.b243_193,aGate,aMem,j,rfl,rfl⟩⟩

private theorem helper_bounded (j L : ℕ) : joint L (helper j)≤2^65*helper j := by
  have five : helper j%2304=2098 := by unfold helper; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (helper j) := by
    unfold Row314OwnThreeFourFive.Raised helper
    omega
  have off : ¬(2^22:ℕ)∣3*helper j-278 := by
    rintro ⟨k,eq⟩
    unfold helper at eq
    norm_num at eq
    omega
  have active := kept (aFoot j) (helper_donor j)
  rw [show joint L (helper j)=Row314ShieldFloor.price' Allowed (helper j)*helper j from
    ThreeRow314Price.at_open314 (fiveLive five off) (by omega),Row314ShieldFloor.off active.2,
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : helper j%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : helper j%576≠82)]
  exact Nat.mul_le_mul_right _ (Row314StratifiedPrice.at_middle grade five nr active.1 (.inl (aFoot j)))

/-- The current-rank comparison at every index where caller gate 4 and helper gate 1
have both straight contacts. -/
theorem paid_of_contacts (j L : ℕ) {p : ℕ × ℕ} (mem : p∈cellMods) (cell : caller j%p.1=p.2)
    (left : Row314SmallerTransfers.Meets (caller j) (helper j))
    (right : Row314SmallerTransfers.Meets (9*caller j-1) (9*helper j-1)) :
    ∃ h, caller j=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  let v := (caller j-2098)/2304
  have form : caller j=82+288*(7+8*v) := by unfold v caller; omega
  have phase : v%4096=3571 := by unfold v caller; omega
  have off := named_off phase
  have protectedC := kept (cFoot j) (caller_donor j)
  have pos : 0<helper j := by unfold helper; omega
  have unit : helper j%9=1 := by unfold helper; omega
  have size : helper j<caller j := by unfold helper caller; omega
  refine ⟨7+8*v,form,⟨Or.inr ⟨by omega,?_⟩,off.1,off.2.1,off.2.2⟩,?_⟩
  · change Kept' (82+288*(7+8*v))
    rwa [←form]
  rw [form] at left right
  refine Or.inr (Or.inr (Or.inl ⟨helper j,pos,unit,?_,left,right⟩))
  change _<joint L (82+288*(7+8*v))
  rw [←form,caller_charged j L mem cell]
  exact (helper_bounded j L).trans_lt (Nat.mul_lt_mul_of_pos_left size (by decide))

private def correct (c : Cell) : Prop :=
  2^c.k1∣21743271936*c.step ∧ 2^c.k2∣2415919104*c.step ∧
  2^c.k3∣9*21743271936*c.step ∧ 2^c.k4∣9*2415919104*c.step ∧
  shortcutStep^[c.k1] (caller c.start)=shortcutStep^[c.k2] (helper c.start) ∧
  shortcutSlope c.k1 (caller c.start)*((21743271936*c.step)/2^c.k1)=
    shortcutSlope c.k2 (helper c.start)*((2415919104*c.step)/2^c.k2) ∧
  shortcutStep^[c.k3] (9*caller c.start-1)=shortcutStep^[c.k4] (9*helper c.start-1) ∧
  shortcutSlope c.k3 (9*caller c.start-1)*((9*21743271936*c.step)/2^c.k3)=
    shortcutSlope c.k4 (9*helper c.start-1)*((9*2415919104*c.step)/2^c.k4)

private instance (c : Cell) : Decidable (correct c) := by unfold correct; infer_instance

private theorem paid_of_cell (c : Cell)
    (mem : (21743271936*c.step,caller c.start%(21743271936*c.step))∈cellMods)
    (verified : correct c) (z L : ℕ) :
    ∃ h, caller (c.start+c.step*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h := by
  obtain ⟨lc,la,uc,ua,left,ls,right,rs⟩ := verified
  have cc : caller (c.start+c.step*z)=caller c.start+(21743271936*c.step)*z := by unfold caller; ring
  have aa : helper (c.start+c.step*z)=helper c.start+(2415919104*c.step)*z := by unfold helper; ring
  apply paid_of_contacts _ L mem (by rw [cc]; exact Nat.add_mul_mod_self_left _ _ _)
  · refine ⟨c.k1,c.k2,?_⟩
    rw [cc,aa,along _ _ _ _ lc,along _ _ _ _ la,left,ls]
  have cPos : 0<caller c.start := by unfold caller; omega
  have aPos : 0<helper c.start := by unfold helper; omega
  have cu : 9*caller (c.start+c.step*z)-1=
      (9*caller c.start-1)+(9*21743271936*c.step)*z := by
    rw [cc]
    simpa only [Nat.mul_assoc] using upper_chart (caller c.start) (21743271936*c.step) z cPos
  have au : 9*helper (c.start+c.step*z)-1=
      (9*helper c.start-1)+(9*2415919104*c.step)*z := by
    rw [aa]
    simpa only [Nat.mul_assoc] using upper_chart (helper c.start) (2415919104*c.step) z aPos
  refine ⟨c.k3,c.k4,?_⟩
  rw [cu,au,along _ _ _ _ uc,along _ _ _ _ ua,right,rs]

private theorem checked0 : p1_0.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem checked1 : p1_1.all (fun c => decide (correct c)) = true := by decide +kernel

private theorem cells_checked : cells1.all (fun c => decide (correct c)) = true := by
  simp only [cells1,List.all_append,checked0,checked1,Bool.and_self]

theorem paid_of_listed (c : Cell) (inList : c∈cells1) (z L : ℕ) :
    ∃ h, caller (c.start+c.step*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h :=
  paid_of_cell c (List.mem_map.mpr ⟨c,List.mem_append_right _ inList,rfl⟩) (of_decide_eq_true (List.all_eq_true.mp cells_checked _ inList)) z L


#print axioms paid_of_listed
end H1

/-- All 150 listed gate-four progressions are paid at the current rank, at every `L`. -/
theorem paid_of_table (L z : ℕ) :
    (∀ c ∈ cells11, ∃ h, caller (c.start+c.step*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h) ∧
    (∀ c ∈ cells1, ∃ h, caller (c.start+c.step*z)=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧
      Row314CommonRank.Paid (joint L) h) :=
  ⟨fun c mem => H11.paid_of_listed c mem z L,fun c mem => H1.paid_of_listed c mem z L⟩

#print axioms caller_donor
#print axioms paid_of_table
end CollatzConjecture.B243Gate4Comparisons
