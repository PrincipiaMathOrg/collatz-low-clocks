import Collatz.Community.Ledger.Row314PhysicalCore
import Collatz.Community.Ledger.Row314FilteredPairs
import Collatz.Community.Ledger.Row314PartialRequests
import Collatz.Community.Ledger.Row314Ray29Transfer

namespace CollatzConjecture.Row314DirectPaths
open ThreeHeightSixGateCertificates (Form value upper endpoint Avoids)
open Row314FourIntervalCore (Gate clock_label)
open Row314CriticalTransfer (Valid Inv)
open ThreeLowPairRank (Q)
open Row314RepriceLower (DirectImages)
open Row314PhysicalCore (check leg)
open private upper_value mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 100000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 8192

/-- The 55 comparison progressions in the 44 direct paths. -/
def menu : List Form := [
  ⟨95287798,80621568⟩,
  ⟨160798159,136048896⟩,
  ⟨122161654,80621568⟩,
  ⟨206147791,136048896⟩,
  ⟨25096375,21233664⟩,
  ⟨50192749,42467328⟩,
  ⟨66923641,56623104⟩,
  ⟨32174263,21233664⟩,
  ⟨64348525,42467328⟩,
  ⟨57198664,37748736⟩,
  ⟨119226286,113246208⟩,
  ⟨3429560503,1719926784⟩,
  ⟨13021612534,6530347008⟩,
  ⟨21973971151,11019960576⟩,
  ⟨38539039285,19327352832⟩,
  ⟨6096996424,3057647616⟩,
  ⟨6674905675,5435817984⟩,
  ⟨570412324,322486272⟩,
  ⟨101731348,51018336⟩,
  ⟨11371526740,10871635968⟩,
  ⟨38459405476,21743271936⟩,
  ⟨112962636982,97844723712⟩,
  ⟨10052461225,8707129344⟩,
  ⟨157812116662,97844723712⟩,
  ⟨14043583135,8707129344⟩,
  ⟨3769672960,3265173504⟩,
  ⟨7021791568,4353564672⟩,
  ⟨65971437328,39182082048⟩,
  ⟨791657247934,470184984576⟩,
  ⟨82328657680,69657034752⟩,
  ⟨351665574895,297538935552⟩,
  ⟨3589136749,3439853568⟩,
  ⟨5455578700,5159780352⟩,
  ⟨6028887628,5159780352⟩,
  ⟨4353548653,3439853568⟩,
  ⟨105547669264,69657034752⟩,
  ⟨450845220079,297538935552⟩,
  ⟨52780800565,41278242816⟩,
  ⟨26390400283,20639121408⟩,
  ⟨7748814412,5159780352⟩,
  ⟨5500166509,3439853568⟩,
  ⟨4131378190,2415919104⟩,
  ⟨8895432268,5159780352⟩,
  ⟨988455445048,587068342272⟩,
  ⟨166813394383,130459631616⟩,
  ⟨616768508188,521838526464⟩,
  ⟨24948082252,15479341056⟩,
  ⟨27241317964,15479341056⟩,
  ⟨8659832158,4831838208⟩,
  ⟨790714683676,521838526464⟩,
  ⟨10547617546,5435817984⟩,
  ⟨17833634335,13947137604⟩,
  ⟨11250673229584,5642219814912⟩,
  ⟨48057074908399,24100653779712⟩,
  ⟨84284878917916,42268920643584⟩]

def exceptional : Form := ⟨13021612534,6530347008⟩
def fifth : Form := ⟨5144340754,2579890176⟩

def Offer (d : ℕ) : Prop := ∃ f ∈ menu, ∃ t, d=value f t
def Extra (d : ℕ) : Prop := ∃ t, d=value exceptional t
def Ready (permit : Bool) (b : ℕ) : Prop :=
  DirectImages b ∧ (permit=true ∨ ∀ t, b≠value fifth t)

noncomputable def bill (permit : Bool) (d : ℕ) : ℕ := by
  classical
  exact if permit=true ∧ Extra d then 96*d-43 else 256*d

def tariff (f : Form) (g : Gate) : Bool :=
  decide (g.atIndex ∈ menu ∧
    ((256*g.atIndex.constant < 243*f.constant ∧ 256*g.atIndex.slope ≤ 243*f.slope) ∨
     (g.atIndex=exceptional ∧ f=fifth)))

def checked (f : Form) (i : ℕ) (gs : List Gate) : Bool :=
  decide (0 < f.constant ∧ 2^i ∣ f.slope) &&
    check (endpoint (upper f) i) (endpoint f i) gs && gs.all (tariff f)

def Path (b : ℕ) : Prop := ∃ f i gs t, b=value f t ∧ checked f i gs=true

theorem catalogue {b : ℕ} (h : DirectImages b) : Path b := by
  cases h with
  | ray0 t => exact ⟨⟨169400530,143327232⟩,16,[⟨⟨95287798,80621568⟩,12,false⟩,⟨⟨160798159,136048896⟩,8,false⟩],t,rfl,by decide +kernel⟩
  | ray1 t => exact ⟨⟨217176274,143327232⟩,16,[⟨⟨122161654,80621568⟩,12,false⟩,⟨⟨206147791,136048896⟩,8,false⟩],t,rfl,by decide +kernel⟩
  | ray2 t => exact ⟨⟨301156498,254803968⟩,20,[⟨⟨25096375,21233664⟩,18,true⟩,⟨⟨50192749,42467328⟩,19,false⟩,⟨⟨66923641,56623104⟩,21,true⟩],t,rfl,by decide +kernel⟩
  | ray3 t => exact ⟨⟨386091154,254803968⟩,20,[⟨⟨32174263,21233664⟩,18,true⟩,⟨⟨64348525,42467328⟩,19,false⟩,⟨⟨57198664,37748736⟩,22,false⟩],t,rfl,by decide +kernel⟩
  | ray4 t => exact ⟨⟨5086988434,4831838208⟩,29,[⟨⟨119226286,113246208⟩,22,true⟩],t,rfl,by decide +kernel⟩
  | ray5 t => exact ⟨⟨5144340754,2579890176⟩,17,[⟨⟨3429560503,1719926784⟩,18,false⟩,⟨⟨13021612534,6530347008⟩,12,false⟩],t,rfl,by decide +kernel⟩
  | ray6 t => exact ⟨⟨23149533394,11609505792⟩,16,[⟨⟨13021612534,6530347008⟩,12,false⟩,⟨⟨21973971151,11019960576⟩,8,false⟩],t,rfl,by decide +kernel⟩
  | ray7 t => exact ⟨⟨41154726034,20639121408⟩,20,[⟨⟨38539039285,19327352832⟩,31,true⟩,⟨⟨6096996424,3057647616⟩,22,false⟩],t,rfl,by decide +kernel⟩
  | ray8 t => exact ⟨⟨94931992018,77309411328⟩,33,[⟨⟨6674905675,5435817984⟩,26,false⟩],t,rfl,by decide +kernel⟩
  | ray9 t => exact ⟨⟨136744552594,77309411328⟩,33,[⟨⟨570412324,322486272⟩,14,true⟩],t,rfl,by decide +kernel⟩
  | ray10 t => exact ⟨⟨154156157074,77309411328⟩,33,[⟨⟨101731348,51018336⟩,5,true⟩],t,rfl,by decide +kernel⟩
  | ray11 t => exact ⟨⟨161728380370,154618822656⟩,34,[⟨⟨11371526740,10871635968⟩,27,false⟩],t,rfl,by decide +kernel⟩
  | ray12 t => exact ⟨⟨173067324562,97844723712⟩,27,[⟨⟨38459405476,21743271936⟩,28,false⟩],t,rfl,by decide +kernel⟩
  | ray13 t => exact ⟨⟨200822465746,173946175488⟩,31,[⟨⟨112962636982,97844723712⟩,27,false⟩,⟨⟨10052461225,8707129344⟩,14,false⟩],t,rfl,by decide +kernel⟩
  | ray14 t => exact ⟨⟨280554874066,173946175488⟩,31,[⟨⟨157812116662,97844723712⟩,27,false⟩,⟨⟨14043583135,8707129344⟩,14,false⟩],t,rfl,by decide +kernel⟩
  | ray15 t => exact ⟨⟨357017716882,309237645312⟩,35,[⟨⟨112962636982,97844723712⟩,27,false⟩,⟨⟨3769672960,3265173504⟩,11,true⟩],t,rfl,by decide +kernel⟩
  | ray16 t => exact ⟨⟨498764220562,309237645312⟩,35,[⟨⟨157812116662,97844723712⟩,27,false⟩,⟨⟨7021791568,4353564672⟩,13,true⟩],t,rfl,by decide +kernel⟩
  | ray17 t => exact ⟨⟨1112012375698,660451885056⟩,25,[⟨⟨65971437328,39182082048⟩,13,false⟩,⟨⟨791657247934,470184984576⟩,15,false⟩],t,rfl,by decide +kernel⟩
  | ray18 t => exact ⟨⟨1387729143442,1174136684544⟩,29,[⟨⟨82328657680,69657034752⟩,17,false⟩,⟨⟨351665574895,297538935552⟩,8,false⟩],t,rfl,by decide +kernel⟩
  | ray19 t => exact ⟨⟨1451960903314,1391569403904⟩,34,[⟨⟨3589136749,3439853568⟩,19,true⟩],t,rfl,by decide +kernel⟩
  | ray20 t => exact ⟨⟨1471344879250,1391569403904⟩,34,[⟨⟨5455578700,5159780352⟩,18,false⟩],t,rfl,by decide +kernel⟩
  | ray21 t => exact ⟨⟨1625963701906,1391569403904⟩,34,[⟨⟨6028887628,5159780352⟩,18,false⟩],t,rfl,by decide +kernel⟩
  | ray22 t => exact ⟨⟨1761198548626,1391569403904⟩,34,[⟨⟨4353548653,3439853568⟩,19,true⟩],t,rfl,by decide +kernel⟩
  | ray23 t => exact ⟨⟨1779108038290,1174136684544⟩,29,[⟨⟨105547669264,69657034752⟩,17,false⟩,⟨⟨450845220079,297538935552⟩,8,false⟩],t,rfl,by decide +kernel⟩
  | ray24 t => exact ⟨⟨1779342873490,1391569403904⟩,34,[⟨⟨52780800565,41278242816⟩,21,false⟩,⟨⟨26390400283,20639121408⟩,20,true⟩],t,rfl,by decide +kernel⟩
  | ray25 t => exact ⟨⟨2089820169874,1391569403904⟩,34,[⟨⟨7748814412,5159780352⟩,18,false⟩],t,rfl,by decide +kernel⟩
  | ray26 t => exact ⟨⟨2225055016594,1391569403904⟩,34,[⟨⟨5500166509,3439853568⟩,19,true⟩],t,rfl,by decide +kernel⟩
  | ray27 t => exact ⟨⟨2379673839250,1391569403904⟩,34,[⟨⟨4131378190,2415919104⟩,28,false⟩],t,rfl,by decide +kernel⟩
  | ray28 t => exact ⟨⟨2399057815186,1391569403904⟩,34,[⟨⟨8895432268,5159780352⟩,18,false⟩],t,rfl,by decide +kernel⟩
  | ray29 t => exact ⟨⟨5004055690642,2972033482752⟩,24,[⟨⟨988455445048,587068342272⟩,28,false⟩],t,rfl,by decide +kernel⟩
  | ray30 t => exact ⟨⟨6005282197906,4696546738176⟩,31,[⟨⟨166813394383,130459631616⟩,29,true⟩],t,rfl,by decide +kernel⟩
  | ray31 t => exact ⟨⟨6244781145490,5283615080448⟩,28,[⟨⟨616768508188,521838526464⟩,31,false⟩],t,rfl,by decide +kernel⟩
  | ray32 t => exact ⟨⟨6728384849554,4174708211712⟩,34,[⟨⟨24948082252,15479341056⟩,18,false⟩],t,rfl,by decide +kernel⟩
  | ray33 t => exact ⟨⟨7346860140178,4174708211712⟩,34,[⟨⟨27241317964,15479341056⟩,18,false⟩],t,rfl,by decide +kernel⟩
  | ray34 t => exact ⟨⟨7482094986898,4174708211712⟩,34,[⟨⟨8659832158,4831838208⟩,29,false⟩],t,rfl,by decide +kernel⟩
  | ray35 t => exact ⟨⟨8005986172306,5283615080448⟩,28,[⟨⟨790714683676,521838526464⟩,31,false⟩],t,rfl,by decide +kernel⟩
  | ray36 t => exact ⟨⟨8100570277522,4174708211712⟩,34,[⟨⟨10547617546,5435817984⟩,26,false⟩],t,rfl,by decide +kernel⟩
  | ray37 t => exact ⟨⟨8896099005586,5283615080448⟩,28,[⟨⟨791657247934,470184984576⟩,15,false⟩],t,rfl,by decide +kernel⟩
  | ray38 t => exact ⟨⟨11101833147538,9393093476352⟩,32,[⟨⟨351665574895,297538935552⟩,8,false⟩],t,rfl,by decide +kernel⟩
  | ray39 t => exact ⟨⟨14232864306322,9393093476352⟩,32,[⟨⟨450845220079,297538935552⟩,8,false⟩],t,rfl,by decide +kernel⟩
  | ray40 t => exact ⟨⟨27023769890578,21134460321792⟩,30,[⟨⟨17833634335,13947137604⟩,2,false⟩],t,rfl,by decide +kernel⟩
  | ray41 t => exact ⟨⟨189640977565330,95105071448064⟩,29,[⟨⟨11250673229584,5642219814912⟩,17,false⟩,⟨⟨48057074908399,24100653779712⟩,8,false⟩],t,rfl,by decide +kernel⟩
  | ray42 t => exact ⟨⟨853384399043986,427972821516288⟩,28,[⟨⟨84284878917916,42268920643584⟩,31,false⟩],t,rfl,by decide +kernel⟩
  | ray43 t => exact ⟨⟨1517127820522642,760840571584512⟩,32,[⟨⟨48057074908399,24100653779712⟩,8,false⟩],t,rfl,by decide +kernel⟩

theorem approved : menu.all (fun f => decide (0 < f.constant ∧ f.constant%9=1 ∧
    f.slope%9=0 ∧ Avoids f.constant f.slope 144 82))=true := by decide +kernel

variable {b d t : ℕ} {permit : Bool} {P : ℕ → Prop} {f x y : Form}

theorem safe (o : Offer d) : Valid d ∧ d%144≠82 := by
  obtain ⟨g,m,s,rfl⟩ := o
  obtain ⟨p,u,v,h⟩ := of_decide_eq_true (List.all_eq_true.mp approved g m)
  exact ⟨⟨by unfold value; omega,mod_val g s 9 1 u v⟩,avoids_at h s⟩

theorem exact_bill (d : ℕ) : bill false d=256*d := by
  unfold bill
  exact if_neg (by simp)

theorem bill_injective (p : Bool) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (eq : bill p x=bill p y) : x=y := by
  unfold bill at eq
  split at eq <;> split at eq <;> omega

theorem bounded {g : Gate} (ok : tariff f g=true)
    (auth : Ready permit (value f t)) :
    Offer (value g.atIndex t) ∧ bill permit (value g.atIndex t) < 243*value f t := by
  obtain ⟨mem,size⟩ := of_decide_eq_true ok
  refine ⟨⟨g.atIndex,mem,t,rfl⟩,?_⟩
  rcases size with ⟨c,s⟩|⟨e,rfl⟩
  · have fixed : bill permit (value g.atIndex t) ≤ 256*value g.atIndex t := by
      unfold bill
      split <;> omega
    apply fixed.trans_lt
    have mul := Nat.mul_le_mul_right t s
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le c mul
  have yes := auth.2.resolve_right (fun no => no t rfl)
  rw [e,bill,if_pos (show permit=true ∧ Extra (value exceptional t) from ⟨yes,t,rfl⟩)]
  change 96*(13021612534+6530347008*t)-43 < 243*(5144340754+2579890176*t)
  omega

theorem steps (inv : Inv P) {gs : List Gate}
    (links : check y x gs=true) (auth : Ready permit (value f t))
    (ok : gs.all (tariff f)=true)
    (pay : ∀ d, Offer d → bill permit d < 243*value f t → Q P d) :
    P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true links
    rw [eq]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp links
    obtain ⟨pos,dvd,rfl⟩ := of_decide_eq_true head
    have first := List.all_eq_true.mp ok g (List.mem_cons_self ..)
    obtain ⟨o,l⟩ := bounded first auth
    have rest : gs.all (tariff f)=true :=
      List.all_eq_true.mpr (fun u m => List.all_eq_true.mp ok u (List.mem_cons_of_mem _ m))
    exact (leg inv pos dvd (pay _ o l)).trans (ih tail rest)

theorem path (inv : Inv P) (ready : Ready permit b)
    (pay : ∀ d, Offer d → bill permit d < 243*b → Q P d) : Q P b := by
  obtain ⟨f,i,gs,t,rfl,ok⟩ := catalogue ready.1
  obtain ⟨all,fees⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sz,links⟩ := Bool.and_eq_true_iff.mp all
  obtain ⟨pos,dvd⟩ := of_decide_eq_true sz
  have l := clock_label inv f i t dvd
  have h := clock_label inv (upper f) i t (dvd_mul_of_dvd_right dvd 9)
  rw [upper_value f t pos] at h
  exact l.trans ((steps inv links ready fees pay).trans h.symm)

#print axioms catalogue
#print axioms approved
#print axioms safe
#print axioms bill_injective
#print axioms bounded
#print axioms path
end CollatzConjecture.Row314DirectPaths

namespace CollatzConjecture.Row314DirectRank

open Row314DirectPaths (Ready Offer Extra bill path safe bill_injective exact_bill)
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Inv Valid Active Link Distinct)
open Row314CriticalOriginal (L lp old two_original original_distinct original_buyer)
open Row314RepriceLower (DirectImages)
open Row314FilteredPairs (Filtered)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8192

/-- The cheaper of the old tariff and one of the listed offers. Odd and
even prices keep the two kinds of first failure separate. -/
noncomputable def cost (M : ℕ) (p : Bool) (d : ℕ) : ℕ := by
  classical
  exact if Offer d then min (486*old d) (2*(M*bill p d)+1) else 486*old d

def Paid (M : ℕ) (p : Bool) (d : ℕ) :=
  ∀ P, Row314CriticalTransfer.Inv P → Below (cost M p) P d → Q P d

variable {b d M : ℕ} {p : Bool} {P : ℕ → Prop}

theorem ceiling (d : ℕ) : cost M p d ≤ 486*old d := by
  unfold cost
  split
  · exact min_le_left _ _
  exact le_rfl

theorem cap (hit : Offer d) : cost M p d ≤ 2*(M*bill p d)+1 := by
  unfold cost
  rw [if_pos hit]
  exact min_le_right _ _

theorem protected_price (r : b%144=82) : cost M p b=486*old b := by
  unfold cost
  exact if_neg (fun h => (safe h).2 r)

theorem earlier (eq : cost M p b=486*old b) (low : Below (cost M p) P b) :
    Below old P b := by
  intro d dp u l
  exact low d dp u ((ceiling d).trans_lt (by omega))

theorem replay (h : ℕ) (inv : Inv P)
    (known : Below Row314ResidualBuyerRank.rank P (parent h) → Q P (parent h))
    (low : Below (cost M p) P (parent h)) : Q P (parent h) :=
  (Row314CriticalHead.step inv (parent h)).mpr known
    (earlier (protected_price (b:=parent h) (by unfold parent; omega)) low)

theorem one (h : DirectImages b) : b%576=82 := by cases h <;> omega

theorem ordinary (h : DirectImages b) (no : ¬Discounted b) : old b=L*b :=
  Row314CriticalOriginal.at_shield (one h) (Row314CarrySixShield.direct h) no

theorem floor (h : DirectImages b) : b ≤ old b := by
  classical
  by_cases mark : Discounted b
  · exact (Row314CostlyTerminalLift.at_discount mark).symm.le
  rw [ordinary h mark]
  exact Nat.le_mul_of_pos_left b lp

theorem purchase (mp : 0 < M) (h : Ready p b) (room : M*b ≤ old b) : Paid M p b := by
  intro P inv low
  apply path inv h
  intro d o lt
  have v := (safe o).1
  have eq : cost M p b=486*old b := protected_price (by have := one h.1; omega)
  have k := Nat.mul_lt_mul_of_pos_left lt mp
  rw [mul_left_comm M 243] at k
  exact low d v.1 v.2 ((cap o).trans_lt (by omega))

/-- Every parameter of every direct row, including selected terminal buyers. -/
theorem all_direct (h : DirectImages b) : Paid 1 true b :=
  purchase (by decide) ⟨h,.inl rfl⟩ (by rw [one_mul]; exact floor h)

/-- At ordinary scale the selected terminal phase keeps its prior guard. -/
theorem all_ordinary (h : DirectImages b) (no : ¬Discounted b) : Paid L true b :=
  purchase lp ⟨h,.inl rfl⟩ (ordinary h no).symm.le

theorem strict_ordinary (h : DirectImages b) (no : ¬Discounted b)
    (away : ∀ t, b≠ThreeHeightSixGateCertificates.value Row314DirectPaths.fifth t) :
    Paid L false b := purchase lp ⟨h,.inr away⟩ (ordinary h no).symm.le

theorem price29 (t : ℕ) : old (Row314Ray29Transfer.B t)=L*Row314Ray29Transfer.B t := by
  apply ordinary (.ray29 t)
  rintro ⟨_,h,_,_,_,term,_⟩
  exact Row314Ray29Transfer.no_terminal h t term

theorem ray29 (t : ℕ) : Paid L true (Row314Ray29Transfer.B t) :=
  purchase lp ⟨.ray29 t,.inl rfl⟩ (price29 t).symm.le

theorem ray40 (t : ℕ) : Paid L true (Row314Ray40Price.buyer t) :=
  purchase lp ⟨.ray40 t,.inl rfl⟩ (original_buyer t).symm.le

structure Moved (M : ℕ) (p : Bool) (d : ℕ) : Prop where
  offered : Offer d
  exact_cost : cost M p d=2*(M*bill p d)+1
  cut : cost M p d < 486*old d

theorem classify (a : Active (cost M p) d) :
    (Active old d ∧ cost M p d=486*old d) ∨ Moved M p d := by
  obtain ⟨v,P,inv,low,bad⟩ := a
  rcases (ceiling (M:=M) (p:=p) d).eq_or_lt with e|e
  · exact .inl ⟨⟨v,P,inv,earlier e low,bad⟩,e⟩
  have yes : Offer d := by
    by_contra no
    unfold cost at e
    rw [if_neg no] at e
    omega
  have f : cost M p d=2*(M*bill p d)+1 := by
    unfold cost at e ⊢
    rw [if_pos yes] at e ⊢
    omega
  exact .inr ⟨yes,f,e⟩

theorem distinct (mp : 0 < M) (p : Bool) : Distinct (cost M p) := by
  intro b d a f eq
  rcases classify a with ⟨x,xp⟩|x <;> rcases classify f with ⟨y,yp⟩|y
  · rw [xp,yp] at eq
    exact original_distinct x y (by omega)
  · rw [xp,y.exact_cost] at eq
    omega
  · rw [x.exact_cost,yp] at eq
    omega
  rw [x.exact_cost,y.exact_cost] at eq
  exact bill_injective p a.1.1 f.1.1 (Nat.eq_of_mul_eq_mul_left mp (by omega))

theorem forward (mp : 0 < M) (p : Bool) (a : Active old b) :
    ∃! d, Link old b (cost M p) d :=
  Row314CriticalTransfer.exists_link a (distinct mp p)

theorem reverse (a : Active (cost M p) d) :
    ∃! b, Link (cost M p) d old b :=
  Row314CriticalTransfer.exists_link a original_distinct

theorem same (h : Active (cost M p) d) (eq : cost M p d=486*old d) :
    Link (cost M p) d old d := by
  obtain ⟨v,P,inv,low,miss⟩ := h
  exact ⟨v,v,⟨P,inv,low,earlier eq low,miss⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl⟩⟩

theorem budget (link : Link (cost M p) d old b) (m : Moved M p d) :
    M*bill p d < 243*old b := by
  have h := link.first_cost.trans (ceiling b)
  rw [m.exact_cost] at h
  omega

theorem relative (link : Link (cost L p) d old b) (m : Moved L p d) :
    bill p d < 243*b := by
  have h := budget link m
  have le : old b ≤ L*b := by
    obtain ⟨_,e|e⟩ := two_original link.flip.active
    · exact e.trans_le (Nat.le_mul_of_pos_left b lp)
    exact e.le
  have lt := h.trans_le (Nat.mul_le_mul_left 243 le)
  rw [mul_left_comm 243 L] at lt
  by_contra! ge
  exact (not_le_of_gt lt) (Nat.mul_le_mul_left _ ge)

theorem physical (link : Link (cost L false) d old b) (m : Moved L false d) :
    256*d < 243*b ∧ 20*d < 19*b := by
  have e := relative link m
  rw [exact_bill] at e
  omega

theorem exception (link : Link (cost L true) d old b) (m : Moved L true d) :
    256*d < 243*b ∨ (Extra d ∧ 96*d ≤ 243*b+42) := by
  have h := relative link m
  unfold bill at h
  split at h
  · rename_i t
    exact .inr ⟨t.2,by omega⟩
  exact .inl h

/-- The actual first new comparison needed by a direct buyer satisfies
its physical bound even at the cheaper, unit-scale offer. -/
theorem direct_bound (mp : 0 < M) (h : Ready p b)
    (l : Link old b (cost M p) d) (m : Moved M p d) : bill p d < 243*b := by
  by_contra! ge
  obtain ⟨P,inv,_,low,no⟩ := l.separated
  apply no
  apply path inv h
  intro c o lt
  have v := (safe o).1
  have g := Nat.mul_lt_mul_of_pos_left (lt.trans_le ge) mp
  exact low c v.1 v.2 ((cap o).trans_lt (by rw [m.exact_cost]; omega))

theorem actually_moved (mp : 0 < M) (h : Ready p b) (room : M*b ≤ old b)
    (l : Link old b (cost M p) d) : Moved M p d ∧ bill p d < 243*b := by
  rcases classify l.flip.active with ⟨_,eq⟩|m
  · have g : d=b := (same l.flip.active eq).unique l.flip original_distinct
    obtain ⟨_,P,inv,low,no⟩ := l.flip.active
    rw [g] at low no
    exact (no (purchase mp h room P inv low)).elim
  exact ⟨m,direct_bound mp h l m⟩

theorem every_direct (a : Active old b) (h : DirectImages b) :
    ∃! d, Link old b (cost 1 true) d ∧ Moved 1 true d ∧ bill true d < 243*b := by
  obtain ⟨d,l,u⟩ := forward (by decide : 0 < 1) true a
  exact ⟨d,⟨l,actually_moved (by decide) ⟨h,.inl rfl⟩ (by rw [one_mul]; exact floor h) l⟩,
    fun _ r => u _ r.1⟩

theorem every_strict (a : Active old b) (h : Ready false b) (no : ¬Discounted b) :
    ∃! d, Link old b (cost L false) d ∧ Moved L false d ∧ 20*d < 19*b := by
  obtain ⟨d,l,u⟩ := forward lp false a
  have m := (actually_moved lp h (ordinary h.1 no).symm.le l).1
  exact ⟨d,⟨l,m,(physical l.flip m).2⟩,fun _ r => u _ r.1⟩

def Guarded (b : ℕ) :=
  ∃ h j c n, b=parent h ∧ Filtered h j c n ∧ ¬Row314PartialRequests.Family (parent j)

theorem guarded (a : Active old b) : Guarded b := by
  obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards a
  obtain ⟨j,c,n,k,x⟩ := Row314RequestedHead.from_old a
  have f := Row314FilteredPairs.need (Row314PairedFrontier.keep k x) x
  exact ⟨h,j,c,n,rfl,f,Row314PartialAudit.outside f.kept.1.revised.2.1⟩

def Needed (M : ℕ) (p : Bool) (d : ℕ) : Prop :=
  (Guarded d ∧ (Ready p d → old d < M*d)) ∨
  (Moved M p d ∧ ∃ b, Guarded b ∧ Link (cost M p) d old b ∧
    M*bill p d < 243*old b ∧ (Ready p b → bill p d < 243*b) ∧
    (M=L → bill p d < 243*b))

theorem needed (mp : 0 < M) (a : Active (cost M p) d) : Needed M p d := by
  rcases classify a with ⟨v,_⟩|m
  · refine .inl ⟨guarded v,?_⟩
    intro hd
    by_contra! ge
    obtain ⟨_,P,inv,low,bad⟩ := a
    exact bad (purchase mp hd ge P inv low)
  obtain ⟨b,l,_⟩ := reverse a
  refine .inr ⟨m,b,guarded l.flip.active,l,budget l m,fun h => direct_bound mp h l.flip m,?_⟩
  intro eq
  subst M
  exact relative l m

def Remaining (M : ℕ) (p : Bool) (P : ℕ → Prop) :=
  ∀ d, Valid d → Needed M p d → Below (cost M p) P d → Q P d

theorem all (mp : 0 < M) (inv : Inv P) (solve : Remaining M p P) :
    ∀ b, Valid b → Q P b := by
  have h (k : ℕ) : ∀ d, Valid d → cost M p d=k → Q P d := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d v eq
      have low : Below (cost M p) P d := fun c pos u lt => ih _ (lt.trans_eq eq) c ⟨pos,u⟩ rfl
      by_contra no
      exact no (solve d v (needed mp ⟨v,P,inv,low,no⟩) low)
  exact fun d v => h _ d v rfl

theorem open_steps_iff (mp : 0 < M) (p : Bool) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining M p ReachesOne := by
  constructor
  · intro done d v _ _
    have ok := collatz_of_open_steps done.1 done.2
    have pos := v.1
    exact iff_of_true (ok _ pos) (ok (9*d-1) (by omega))
  intro solve
  have gates := all mp reachesOne_shortcut_invariant solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates (parent h) ⟨by unfold parent; omega,by unfold parent; omega⟩

#print axioms replay
#print axioms purchase
#print axioms all_direct
#print axioms all_ordinary
#print axioms strict_ordinary
#print axioms ray29
#print axioms ray40
#print axioms classify
#print axioms distinct
#print axioms forward
#print axioms reverse
#print axioms physical
#print axioms exception
#print axioms every_direct
#print axioms every_strict
#print axioms needed
#print axioms all
#print axioms open_steps_iff
end CollatzConjecture.Row314DirectRank
