import Collatz.Community.Ledger.WalletDyadicCallerAudit
namespace CollatzConjecture.WalletDyadicShieldLocations
open ThreeHeightSixGateCertificates (Form Gate value)
open HeavyLockOwnerCover (apart apart_sound)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open WalletDyadicCallerAudit (no_cheap)
set_option maxHeartbeats 100000000
set_option maxRecDepth 60000
def dyadic (b : ℕ) := b%1073741824=909405970
def slice (b : ℕ) := b%2348273369088=1192762830610
private theorem miss {a d t : ℕ} (off : apart a d 909405970 1073741824=true)
    (here : dyadic (a+d*t)) : False :=by
  have loc : (a+d*t)%1073741824=909405970%1073741824 :=here
  rw [apart_sound (show (a+d*t)%d=a%d by simp) loc] at off
  contradiction
def allowed (f g : Form) := apart g.constant g.slope 909405970 1073741824 || decide (
  (f.constant=1152946 ∧ f.slope=1119744 ∧ g.constant=5042987794 ∧ g.slope=4897760256) ∨
  (f.constant=13184434 ∧ f.slope=10077696 ∧ g.constant=21625767442 ∧ g.slope=16529940864) ∨
  (f.constant=45426610 ∧ f.slope=30233088 ∧ g.constant=165393231634 ∧ g.slope=110075314176) ∨
  (f.constant=2056114 ∧ f.slope=1119744 ∧ g.constant=15176431954 ∧ g.slope=8264970432) ∨
  (f.constant=34187698 ∧ f.slope=30233088 ∧ g.constant=6230707858 ∧ g.slope=5509980288))
def all_allowed (f : Form) (book : List Gate) := book.all fun g=>allowed f g.form
theorem incoming_certificate {f book} (reg : Row314CarrySix.Book f book) : all_allowed f book=true :=by
  cases reg <;> decide +kernel
theorem incoming {b c : ℕ} (cheap : CheapSix b) (src : Row314CarrySix.Edge b c) (here : dyadic c) : slice c :=by
  obtain ⟨f,book,reg,g,mem,t,rfl,rfl⟩:=src
  have pass:=List.all_eq_true.mp (incoming_certificate reg) g mem
  rcases Bool.or_eq_true_iff.mp pass with off|hit
  · exact (miss off here).elim
  replace hit:=of_decide_eq_true hit
  dsimp only [value] at cheap here ⊢
  rcases hit with v|v|v|v|v
  · obtain ⟨ha,hs,hc,hm⟩:=v
    rw [ha,hs] at cheap
    rw [hc,hm] at here ⊢
    unfold dyadic at here
    exfalso;apply no_cheap (c:=1152946+1119744*t) _ cheap
    refine ⟨(337387858354,1174136684544),by decide +kernel,?_⟩
    change (1152946+1119744*t)%1174136684544=337387858354%1174136684544
    omega
  · obtain ⟨ha,hs,hc,hm⟩:=v
    rw [ha,hs] at cheap
    rw [hc,hm] at here ⊢
    unfold dyadic at here
    exfalso;apply no_cheap (c:=13184434+10077696*t) _ cheap
    refine ⟨(73853944746418,84537841287168),by decide +kernel,?_⟩
    change (13184434+10077696*t)%84537841287168=73853944746418%84537841287168
    omega
  · obtain ⟨ha,hs,hc,hm⟩:=v
    rw [ha,hs] at cheap
    rw [hc,hm] at here ⊢
    unfold dyadic at here
    unfold slice;omega
  · obtain ⟨ha,hs,hc,hm⟩:=v
    rw [ha,hs] at cheap
    rw [hc,hm] at here ⊢
    unfold dyadic at here
    exfalso;apply no_cheap (c:=2056114+1119744*t) _ cheap
    refine ⟨(13830037462450,18786186952704),by decide +kernel,?_⟩
    change (2056114+1119744*t)%18786186952704=13830037462450%18786186952704
    omega
  · obtain ⟨ha,hs,hc,hm⟩:=v
    rw [ha,hs] at cheap
    rw [hc,hm] at here ⊢
    unfold dyadic at here
    exfalso;apply no_cheap (c:=34187698+30233088*t) _ cheap
    refine ⟨(103893531753394,253613523861504),by decide +kernel,?_⟩
    change (34187698+30233088*t)%253613523861504=103893531753394%253613523861504
    omega
theorem direct {b : ℕ} (hit : Row314RepriceLower.DirectImages b) (here : dyadic b) : slice b :=by
  cases hit with
  | ray0 t=>exact (miss (a:=169400530) (d:=143327232) (by decide +kernel) here).elim
  | ray1 t=>exact (miss (a:=217176274) (d:=143327232) (by decide +kernel) here).elim
  | ray2 t=>exact (miss (a:=301156498) (d:=254803968) (by decide +kernel) here).elim
  | ray3 t=>exact (miss (a:=386091154) (d:=254803968) (by decide +kernel) here).elim
  | ray4 t=>exact (miss (a:=5086988434) (d:=4831838208) (by decide +kernel) here).elim
  | ray5 t=>exact (miss (a:=5144340754) (d:=2579890176) (by decide +kernel) here).elim
  | ray6 t=>exact (miss (a:=23149533394) (d:=11609505792) (by decide +kernel) here).elim
  | ray7 t=>exact (miss (a:=41154726034) (d:=20639121408) (by decide +kernel) here).elim
  | ray8 t=>exact (miss (a:=94931992018) (d:=77309411328) (by decide +kernel) here).elim
  | ray9 t=>exact (miss (a:=136744552594) (d:=77309411328) (by decide +kernel) here).elim
  | ray10 t=>exact (miss (a:=154156157074) (d:=77309411328) (by decide +kernel) here).elim
  | ray11 t=>exact (miss (a:=161728380370) (d:=154618822656) (by decide +kernel) here).elim
  | ray12 t=>exact (miss (a:=173067324562) (d:=97844723712) (by decide +kernel) here).elim
  | ray13 t=>exact (miss (a:=200822465746) (d:=173946175488) (by decide +kernel) here).elim
  | ray14 t=>exact (miss (a:=280554874066) (d:=173946175488) (by decide +kernel) here).elim
  | ray15 t=>exact (miss (a:=357017716882) (d:=309237645312) (by decide +kernel) here).elim
  | ray16 t=>exact (miss (a:=498764220562) (d:=309237645312) (by decide +kernel) here).elim
  | ray17 t=>exact (miss (a:=1112012375698) (d:=660451885056) (by decide +kernel) here).elim
  | ray18 t=>exact (miss (a:=1387729143442) (d:=1174136684544) (by decide +kernel) here).elim
  | ray19 t=>exact (miss (a:=1451960903314) (d:=1391569403904) (by decide +kernel) here).elim
  | ray20 t=>exact (miss (a:=1471344879250) (d:=1391569403904) (by decide +kernel) here).elim
  | ray21 t=>exact (miss (a:=1625963701906) (d:=1391569403904) (by decide +kernel) here).elim
  | ray22 t=>exact (miss (a:=1761198548626) (d:=1391569403904) (by decide +kernel) here).elim
  | ray23 t=>exact (miss (a:=1779108038290) (d:=1174136684544) (by decide +kernel) here).elim
  | ray24 t=>exact (miss (a:=1779342873490) (d:=1391569403904) (by decide +kernel) here).elim
  | ray25 t=>exact (miss (a:=2089820169874) (d:=1391569403904) (by decide +kernel) here).elim
  | ray26 t=>exact (miss (a:=2225055016594) (d:=1391569403904) (by decide +kernel) here).elim
  | ray27 t=>exact (miss (a:=2379673839250) (d:=1391569403904) (by decide +kernel) here).elim
  | ray28 t=>exact (miss (a:=2399057815186) (d:=1391569403904) (by decide +kernel) here).elim
  | ray29 t=>exact (miss (a:=5004055690642) (d:=2972033482752) (by decide +kernel) here).elim
  | ray30 t=>exact (miss (a:=6005282197906) (d:=4696546738176) (by decide +kernel) here).elim
  | ray31 t=>exact (miss (a:=6244781145490) (d:=5283615080448) (by decide +kernel) here).elim
  | ray32 t=>exact (miss (a:=6728384849554) (d:=4174708211712) (by decide +kernel) here).elim
  | ray33 t=>exact (miss (a:=7346860140178) (d:=4174708211712) (by decide +kernel) here).elim
  | ray34 t=>exact (miss (a:=7482094986898) (d:=4174708211712) (by decide +kernel) here).elim
  | ray35 t=>exact (miss (a:=8005986172306) (d:=5283615080448) (by decide +kernel) here).elim
  | ray36 t=>exact (miss (a:=8100570277522) (d:=4174708211712) (by decide +kernel) here).elim
  | ray37 t=>exact (miss (a:=8896099005586) (d:=5283615080448) (by decide +kernel) here).elim
  | ray38 t=>exact (miss (a:=11101833147538) (d:=9393093476352) (by decide +kernel) here).elim
  | ray39 t=>exact (miss (a:=14232864306322) (d:=9393093476352) (by decide +kernel) here).elim
  | ray40 t=>unfold slice;omega
  | ray41 t=>exact (miss (a:=189640977565330) (d:=95105071448064) (by decide +kernel) here).elim
  | ray42 t=>exact (miss (a:=853384399043986) (d:=427972821516288) (by decide +kernel) here).elim
  | ray43 t=>exact (miss (a:=1517127820522642) (d:=760840571584512) (by decide +kernel) here).elim
theorem confined {b : ℕ} (here : dyadic b) (sh : Shield b) : slice b :=by
  cases sh with
  | seed _ menu=>
    rcases menu with d|⟨a,cheap,edge⟩
    · exact direct d here
    · exact incoming cheap edge here
  | next _ tr=>
    have phase:=(HeavyLockShieldLinear.linear tr).2.2
    unfold dyadic at here;omega
#print axioms confined
end CollatzConjecture.WalletDyadicShieldLocations
