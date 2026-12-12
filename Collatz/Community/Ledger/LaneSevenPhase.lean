import Collatz.Community.Ledger.LaneSevenDirect
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314CompSixCuts

namespace CollatzConjecture.LaneSevenPhase
open LaneSevenDirect Row314FootRank
open ThreeHeightSixGateCertificates (Gate)
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

structure Chart where
  r : ℕ
  m : ℕ
  x : ℕ
  dx : ℕ
  u : ℕ
  du : ℕ

def Tag (t : ℕ) := Window (helper t) ∧ Foot (port t)
def good (c : Chart) (g : Gate) : Bool := decide (
    helper c.r%2^48=85900076987186 ∧ (82944*c.m)%2^48=0 ∧
    port c.r%g.form.slope=g.form.constant%g.form.slope ∧ (147456*c.m)%g.form.slope=0 ∧
    3^13*helper c.r+25901058463690=2^42*c.x ∧
    3^13*(82944*c.m)=2^42*c.dx ∧ c.x<c.dx ∧ c.u<c.du ∧
    Nat.powMod 2 (860+4374*c.u) c.dx=c.x ∧
    (c.x*Nat.powMod 2 (4374*c.du) c.dx)%c.dx=c.x)

def Valid (c : Chart) : Prop :=
  ∃ gs, CompanionBook gs ∧ ∃ g∈gs, good c g=true

private theorem base_mod (a b d z m r : ℕ) (init : a%m=r) (step : b*d%m=0) :
    (a+b*(d*z))%m=r := by
  rw [←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (b*d),step,zero_mul,Nat.zero_mod,add_zero,
    Nat.mod_mod,init]

theorem physical {c : Chart} (v : Valid c) (z : ℕ) :
    Tag (c.r+c.m*z) ∧ 3^13*helper (c.r+c.m*z)+25901058463690=2^42*(c.x+c.dx*z) := by
  obtain ⟨gs,book,g,mem,ok⟩:=v
  unfold good at ok
  obtain ⟨win,step,foot,sp,init,slope,_⟩:=of_decide_eq_true ok
  have a : helper (c.r+c.m*z)=helper c.r+82944*(c.m*z) := by unfold helper;ring
  have b : port (c.r+c.m*z)=port c.r+147456*(c.m*z) := by unfold port;ring
  refine ⟨⟨?_,⟨gs,book,g,mem,?_⟩⟩,?_⟩
  · unfold Window;rw [a];exact base_mod _ _ _ _ _ _ win step
  · rw [b];exact base_mod _ _ _ _ _ _ foot sp
  rw [a];linear_combination init+z*slope

def power (c : Chart) (n : ℕ) := 2^(860+4374*(c.u+c.du*n))

theorem pure_power {c : Chart} (v : Valid c) (n : ℕ) :
    ∃ t, Tag t ∧ 3^13*helper t+25901058463690=2^42*power c n ∧ 2^15 ∣ power c n := by
  have vv:=v
  obtain ⟨_,_,_,_,ok⟩:=v
  unfold good at ok
  obtain ⟨_,_,_,_,_,_,sm,_,init,step⟩:=of_decide_eq_true ok
  have base : 2^(860+4374*c.u) ≡ c.x [MOD c.dx] := by
    unfold Nat.ModEq;rw [Nat.mod_eq_of_lt sm];exact (Nat.powMod_def ..).symm.trans init
  have jump : c.x*2^(4374*c.du) ≡ c.x [MOD c.dx] := by
    have modpow : 2^(4374*c.du) ≡ Nat.powMod 2 (4374*c.du) c.dx [MOD c.dx] :=
      by rw [Nat.powMod_def];exact (Nat.mod_modEq ..).symm
    exact (modpow.mul_left c.x).trans (step.trans (Nat.mod_eq_of_lt sm).symm : _%c.dx=c.x%c.dx)
  have phase : power c n ≡ c.x [MOD c.dx] := by
    unfold power
    induction n with
    | zero => simpa using base
    | succ n ih =>
      rw [show 860+4374*(c.u+c.du*(n+1))=(860+4374*(c.u+c.du*n))+4374*c.du by ring,pow_add]
      exact (ih.mul_right _).trans jump
  have hr : power c n%c.dx=c.x := Eq.trans phase (Nat.mod_eq_of_lt sm)
  have split := Nat.mod_add_div (power c n) c.dx
  rw [hr] at split
  obtain ⟨tag,eq⟩:=physical vv (power c n/c.dx)
  rw [split] at eq
  exact ⟨_,tag,eq,Nat.pow_dvd_pow 2 (by omega)⟩

def row0 : Chart := ⟨40170441168953561,48693796581408768,1207836279724864,1464114717117504,6469573,3486784401⟩

theorem valid0 : Valid row0 := by
  refine ⟨b729_54,.of729_54,⟨⟨14031830674,13060694016⟩,13,false⟩,
    List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩,?_⟩
  decide +kernel

def row1 : Chart := ⟨1285374231572947161,1314732507698036736,38648358960945664,39531097362172608,89581932688,94143178827⟩

theorem valid1 : Valid row1 := by
  refine ⟨b6561_858,.of6561_858,⟨⟨6230707858,5509980288⟩,7,false⟩,
    List.mem_iff_getElem.mpr ⟨12,by decide,rfl⟩,?_⟩
  decide +kernel

def row2 : Chart := ⟨2843914646637289689,3944197523094110208,85510220617248448,118593292086517824,29535299833,282429536481⟩

theorem valid2 : Valid row2 := by
  refine ⟨b2187_674,.of2187_674,⟨⟨21625767442,16529940864⟩,7,false⟩,
    List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩,?_⟩
  decide +kernel

def row3 : Chart := ⟨2545042372318240985,3944197523094110208,76523792651268736,118593292086517824,27585245974,282429536481⟩

theorem valid3 : Valid row3 := by
  refine ⟨b243_203,.of243_203,⟨⟨15176431954,8264970432⟩,6,true⟩,
    List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩,?_⟩
  decide +kernel

def row4 : Chart := ⟨11345175550002503897,35497777707846991872,341124325010678272,1067339628778660416,478918719202,2541865828329⟩

theorem valid4 : Valid row4 := by
  refine ⟨b19683_12894,.of19683_12894,⟨⟨492454744210,297538935552⟩,8,false⟩,
    List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩,?_⟩
  decide +kernel

def rows := [row0,row1,row2,row3,row4]

theorem valid {c : Chart} (mem : c∈rows) : Valid c := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4

theorem distinct : (rows.map fun c => c.u%3486784401).Nodup ∧
    ∀ c∈rows, 3486784401 ∣ c.du := by decide +kernel

theorem widen (n : ℕ) :
    2^15*(11609300171300+22876792454961*n)=row0.x+row0.dx*(259+512*n) := by
  simp only [row0];omega

open ThreeRow224Price (Live)
def buyer (t : ℕ) := caller (helper t)

theorem phase_at {t : ℕ} (tag : Tag t) :
    ∃ v, buyer t=2098+2304*v ∧ v%4096=2639 := by
  have phase : buyer t%9437184=6082354 := (coordinates tag.1).1
  exact ⟨2639+4096*(buyer t/9437184),by omega,by omega⟩

theorem live {t : ℕ} (tag : Tag t) : Live (buyer t) := by
  obtain ⟨v,form,_⟩ := phase_at tag
  have row : buyer t%288=82 := by rw [form]; omega
  have index : buyer t/288=7+8*v := by rw [form];omega
  have off : buyer t%4194304=839474 := (coordinates tag.1).2.2.1
  apply ThreeRow224Price.live_of_cheap ?_ (.inr row)
  exact Or.inr (Or.inr ⟨row,by rw [index];omega,by rw [index];omega,by omega⟩)


theorem exclusions {t : ℕ} (tag : Tag t) :
    ∃ h, buyer t=82+288*h ∧ h%8=7 ∧ h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h := by
  obtain ⟨v,form,phase⟩:=phase_at tag
  refine ⟨7+8*v,by omega,by omega,by omega,?_⟩
  rintro ⟨z,eq|eq|eq|eq|eq|eq⟩ <;> omega

theorem carrier {t : ℕ} (tag : Tag t) :
    Foot (buyer t) ∧ ∃ j, buyer t=15519538+9437184*j ∧ ((613810+373248*j-946)/4608)%81=52 := by
  have phase : buyer t%9437184=6082354 := (coordinates tag.1).1
  have pos : 15519538≤buyer t := (coordinates tag.1).2.1
  let g : Gate := ⟨⟨15519538,9437184⟩,20,false⟩
  have mem : g∈b81_52 := List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩
  let i:=buyer t/9437184-1
  have form : buyer t=15519538+9437184*i := by unfold i;omega
  have ft : Foot (buyer t) := by
    rw [form]
    exact Row314FootRank.in_foot .of81_52 mem i
  refine ⟨ft,i,form,?_⟩
  have eq : 613810+373248*i-946=4608*(133+81*i) := by omega
  rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<4608)];omega

theorem compatible {t h : ℕ} (tag : Tag t) (form : buyer t=82+288*h)
    (W : ℕ → ℕ) (low : W (helper t)=helper t) (high : buyer t≤W (buyer t)) :
    Row314CommonRank.Paid W h := by
  have unit : helper t%9=1 := (coordinates tag.1).2.2.2
  have pos : 0<helper t := by unfold helper;omega
  refine Or.inr (Or.inr (Or.inl ⟨helper t,pos,unit,?_,⟨24,22,?_⟩,⟨50,48,?_⟩⟩))
  · change _<W (82+288*h)
    rw [←form,low]
    apply lt_of_lt_of_le _ high
    unfold buyer caller;omega
  · change shortcutStep^[24] (82+288*h)=_
    rw [←form]
    exact (direct tag.1).1
  change shortcutStep^[50] (9*(82+288*h)-1)=_
  rw [←form]
  exact (direct tag.1).2

#print axioms live
#print axioms exclusions
#print axioms carrier
#print axioms compatible

#print axioms physical
#print axioms pure_power
#print axioms valid
#print axioms distinct
#print axioms widen
end CollatzConjecture.LaneSevenPhase
