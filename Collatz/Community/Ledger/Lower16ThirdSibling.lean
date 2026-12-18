import Collatz.Community.Ledger.Lower16ThirdSiblingData
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
namespace CollatzConjecture.Lower16ThirdSibling
open Lower16ThirdSiblingData ThreeHeightSixGateCertificates
open HeavyLockOwnerCover (apart)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 45000
set_option maxHeartbeats 120000000
def cheapTickets (rs : List Row314FootOne.Ticket) := rs.all (fun r=>cheapForm r.gate.form.constant r.gate.form.slope)
def cheapInputs (gs : List Gate) := gs.all (fun g=>cheapForm g.form.constant g.form.slope)
theorem sixDonor {b : ℕ} (src : Row314TwoFamilyIndependentOne.SixDonor b) (h : owner.hit b=true) :
    OwnerShape b := by
  obtain ⟨_,rs,tag,r,mem,t,eqn⟩:=src
  have cert : cheapTickets rs=true := by cases tag <;> decide +kernel
  exact physical_cheap (List.all_eq_true.mp cert r mem) h eqn
theorem sixEdge {b c : ℕ} (src : Row314CarrySix.Edge b c) (h : owner.hit c=true) :
    OwnerShape c := by
  obtain ⟨f,gs,tag,g,mem,t,_,eqn⟩:=src
  have cert : cheapInputs gs=true := by cases tag <;> decide +kernel
  exact physical_cheap (List.all_eq_true.mp cert g mem) h eqn
theorem sixImage {b : ℕ} (src : Row314TwoFamilyLower.SixImages b) (h : owner.hit b=true) :
    OwnerShape b := by
  cases src with
  | ray0 t _ => exact physical_cheap (a:=123919282) (m:=63700992) (t:=t) (by decide +kernel) h rfl
  | ray1 t _ => exact physical_cheap (a:=146867122) (m:=75497472) (t:=t) (by decide +kernel) h rfl
  | ray2 t _ => exact physical_cheap (a:=363106738) (m:=339738624) (t:=t) (by decide +kernel) h rfl
  | ray3 t _ => exact physical_cheap (a:=610846642) (m:=362797056) (t:=t) (by decide +kernel) h rfl
  | ray4 t _ => exact physical_cheap (a:=1601921458) (m:=1207959552) (t:=t) (by decide +kernel) h rfl
  | ray5 t _ => exact physical_cheap (a:=2316852658) (m:=1811939328) (t:=t) (by decide +kernel) h rfl
  | ray6 t _ => exact physical_cheap (a:=3604323250) (m:=2717908992) (t:=t) (by decide +kernel) h rfl
  | ray7 t _ => exact physical_cheap (a:=3672876466) (m:=2717908992) (t:=t) (by decide +kernel) h rfl
  | ray8 t _ => exact physical_cheap (a:=4593941938) (m:=3623878656) (t:=t) (by decide +kernel) h rfl
  | ray9 t _ => exact physical_cheap (a:=6107508658) (m:=3057647616) (t:=t) (by decide +kernel) h rfl
  | ray10 t _ => exact physical_cheap (a:=6436764082) (m:=4831838208) (t:=t) (by decide +kernel) h rfl
  | ray11 t _ => exact physical_cheap (a:=7422300082) (m:=5804752896) (t:=t) (by decide +kernel) h rfl
  | ray12 t _ => exact physical_cheap (a:=10042519474) (m:=6879707136) (t:=t) (by decide +kernel) h rfl
  | ray13 t _ => exact physical_cheap (a:=14119604146) (m:=9663676416) (t:=t) (by decide +kernel) h rfl
theorem cheap {b : ℕ} (src : CheapSix b) (h : owner.hit b=true) : OwnerShape b := by
  rcases src with ticket|⟨_,a,edge⟩|image
  · exact sixDonor ticket h
  · exact sixEdge edge h
  · exact sixImage image h
def registered (f : Form) (gs : List Gate) := gs.all (fun g=>check f g.form)
theorem edge {b c : ℕ} (src : Row314CarrySix.Edge b c) (budget : CheapSix b) (h : Locked c) :
    Covered c := by
  obtain ⟨f,gs,tag,g,mem,t,rfl,rfl⟩:=src
  have cert : registered f gs=true := by cases tag <;> decide +kernel
  exact gate_result (List.all_eq_true.mp cert g mem) h (cheap budget)
def outside (a d : ℕ) := apart a d Lower16ThirdSiblingData.target.1 Lower16ThirdSiblingData.target.2
def transitions (rs : List Row314FootInterior.Receipt) := rs.all (fun r=>outside r.gate.form.constant r.gate.form.slope)
theorem noTransition {a b : ℕ} (src : Row314ConditionalInterior.Transition a b) : ¬Locked b := by
  obtain ⟨_,f,rs,tag,r,mem,t,_,rfl⟩:=src
  have cert : transitions rs=true := by cases tag <;> decide +kernel
  exact Lower16ThirdSiblingData.off (List.all_eq_true.mp cert r mem) t
theorem noDirect {b : ℕ} (src : Row314RepriceLower.DirectImages b) : ¬Locked b := by
  cases src with
  | ray0 t => exact Lower16ThirdSiblingData.off (g:=⟨169400530,143327232⟩) (by decide +kernel) t
  | ray1 t => exact Lower16ThirdSiblingData.off (g:=⟨217176274,143327232⟩) (by decide +kernel) t
  | ray2 t => exact Lower16ThirdSiblingData.off (g:=⟨301156498,254803968⟩) (by decide +kernel) t
  | ray3 t => exact Lower16ThirdSiblingData.off (g:=⟨386091154,254803968⟩) (by decide +kernel) t
  | ray4 t => exact Lower16ThirdSiblingData.off (g:=⟨5086988434,4831838208⟩) (by decide +kernel) t
  | ray5 t => exact Lower16ThirdSiblingData.off (g:=⟨5144340754,2579890176⟩) (by decide +kernel) t
  | ray6 t => exact Lower16ThirdSiblingData.off (g:=⟨23149533394,11609505792⟩) (by decide +kernel) t
  | ray7 t => exact Lower16ThirdSiblingData.off (g:=⟨41154726034,20639121408⟩) (by decide +kernel) t
  | ray8 t => exact Lower16ThirdSiblingData.off (g:=⟨94931992018,77309411328⟩) (by decide +kernel) t
  | ray9 t => exact Lower16ThirdSiblingData.off (g:=⟨136744552594,77309411328⟩) (by decide +kernel) t
  | ray10 t => exact Lower16ThirdSiblingData.off (g:=⟨154156157074,77309411328⟩) (by decide +kernel) t
  | ray11 t => exact Lower16ThirdSiblingData.off (g:=⟨161728380370,154618822656⟩) (by decide +kernel) t
  | ray12 t => exact Lower16ThirdSiblingData.off (g:=⟨173067324562,97844723712⟩) (by decide +kernel) t
  | ray13 t => exact Lower16ThirdSiblingData.off (g:=⟨200822465746,173946175488⟩) (by decide +kernel) t
  | ray14 t => exact Lower16ThirdSiblingData.off (g:=⟨280554874066,173946175488⟩) (by decide +kernel) t
  | ray15 t => exact Lower16ThirdSiblingData.off (g:=⟨357017716882,309237645312⟩) (by decide +kernel) t
  | ray16 t => exact Lower16ThirdSiblingData.off (g:=⟨498764220562,309237645312⟩) (by decide +kernel) t
  | ray17 t => exact Lower16ThirdSiblingData.off (g:=⟨1112012375698,660451885056⟩) (by decide +kernel) t
  | ray18 t => exact Lower16ThirdSiblingData.off (g:=⟨1387729143442,1174136684544⟩) (by decide +kernel) t
  | ray19 t => exact Lower16ThirdSiblingData.off (g:=⟨1451960903314,1391569403904⟩) (by decide +kernel) t
  | ray20 t => exact Lower16ThirdSiblingData.off (g:=⟨1471344879250,1391569403904⟩) (by decide +kernel) t
  | ray21 t => exact Lower16ThirdSiblingData.off (g:=⟨1625963701906,1391569403904⟩) (by decide +kernel) t
  | ray22 t => exact Lower16ThirdSiblingData.off (g:=⟨1761198548626,1391569403904⟩) (by decide +kernel) t
  | ray23 t => exact Lower16ThirdSiblingData.off (g:=⟨1779108038290,1174136684544⟩) (by decide +kernel) t
  | ray24 t => exact Lower16ThirdSiblingData.off (g:=⟨1779342873490,1391569403904⟩) (by decide +kernel) t
  | ray25 t => exact Lower16ThirdSiblingData.off (g:=⟨2089820169874,1391569403904⟩) (by decide +kernel) t
  | ray26 t => exact Lower16ThirdSiblingData.off (g:=⟨2225055016594,1391569403904⟩) (by decide +kernel) t
  | ray27 t => exact Lower16ThirdSiblingData.off (g:=⟨2379673839250,1391569403904⟩) (by decide +kernel) t
  | ray28 t => exact Lower16ThirdSiblingData.off (g:=⟨2399057815186,1391569403904⟩) (by decide +kernel) t
  | ray29 t => exact Lower16ThirdSiblingData.off (g:=⟨5004055690642,2972033482752⟩) (by decide +kernel) t
  | ray30 t => exact Lower16ThirdSiblingData.off (g:=⟨6005282197906,4696546738176⟩) (by decide +kernel) t
  | ray31 t => exact Lower16ThirdSiblingData.off (g:=⟨6244781145490,5283615080448⟩) (by decide +kernel) t
  | ray32 t => exact Lower16ThirdSiblingData.off (g:=⟨6728384849554,4174708211712⟩) (by decide +kernel) t
  | ray33 t => exact Lower16ThirdSiblingData.off (g:=⟨7346860140178,4174708211712⟩) (by decide +kernel) t
  | ray34 t => exact Lower16ThirdSiblingData.off (g:=⟨7482094986898,4174708211712⟩) (by decide +kernel) t
  | ray35 t => exact Lower16ThirdSiblingData.off (g:=⟨8005986172306,5283615080448⟩) (by decide +kernel) t
  | ray36 t => exact Lower16ThirdSiblingData.off (g:=⟨8100570277522,4174708211712⟩) (by decide +kernel) t
  | ray37 t => exact Lower16ThirdSiblingData.off (g:=⟨8896099005586,5283615080448⟩) (by decide +kernel) t
  | ray38 t => exact Lower16ThirdSiblingData.off (g:=⟨11101833147538,9393093476352⟩) (by decide +kernel) t
  | ray39 t => exact Lower16ThirdSiblingData.off (g:=⟨14232864306322,9393093476352⟩) (by decide +kernel) t
  | ray40 t => exact Lower16ThirdSiblingData.off (g:=⟨27023769890578,21134460321792⟩) (by decide +kernel) t
  | ray41 t => exact Lower16ThirdSiblingData.off (g:=⟨189640977565330,95105071448064⟩) (by decide +kernel) t
  | ray42 t => exact Lower16ThirdSiblingData.off (g:=⟨853384399043986,427972821516288⟩) (by decide +kernel) t
  | ray43 t => exact Lower16ThirdSiblingData.off (g:=⟨1517127820522642,760840571584512⟩) (by decide +kernel) t
theorem shield {b : ℕ} (src : Shield b) (h : Locked b) : Covered b := by
  cases src with
  | seed _ menu =>
    rcases menu with direct|⟨a,eligible,paid⟩
    · exact False.elim (noDirect direct h)
    · exact edge paid eligible h
  | next _ step => exact False.elim (noTransition step h)
theorem phase {z : ℕ} (hit : Row314TwoFamilyIndependentFootprints.Shield (2193284489633362+5066549580791808*z)) :
    z%129140163=76024744 :=by
  have locked : Locked (2193284489633362+5066549580791808*z) :=by change (2193284489633362+5066549580791808*z)%5066549580791808=2193284489633362%5066549580791808;omega
  obtain ⟨f,mem,k,eq⟩:=shield hit locked
  simp only [buyers,List.mem_singleton] at mem
  subst f
  change 2193284489633362+5066549580791808*z=385183137036289010130514+654295038711035754184704*k at eq
  omega
#print axioms phase
#print axioms cheap
#print axioms edge
#print axioms shield
end CollatzConjecture.Lower16ThirdSibling
