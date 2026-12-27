import Collatz.Community.Ledger.PowerEven224
import Collatz.Community.Ledger.PowerAnchorSigns
import Collatz.Community.Ledger.PowerSignBudget

/-!
# Lower signed payments and the full positive interval

Every leaf is charged at the original buyer. The two level-six
comparisons are reused at most four extra times, up to 3^11.
-/
namespace CollatzConjecture.PowerSelective
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314CriticalHead (Head)
open Row314CommonRank (parent)
open Row314CostedPointed (K)
open Row314OrbitRank (Origin)
open Row314PositiveFloor (Pool)
open Row314SignInterval (Offer Window)
open Row314SignLadder (stretch)
open PowerReprice224 (coin Fits spend)
open PowerEven224 (Third Physical cost)
open AffineHelperChain (Hop chain_sound chainOK)
open ThreeHeightSixGateCertificates (Form value)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
set_option maxRecDepth 95000
set_option maxHeartbeats 85000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R w d u n b : ℕ} {x y : Form} {hs : List Hop}

abbrev fee := K*2^651

theorem price : 2^979 < fee ∧ fee ≤ 2^980 ∧ fee=L*2^621 ∧
    PowerSignBudget.fee=2^15*fee ∧ Row314SignBudget.fee=2^48*fee := by decide +kernel

def Ticket (d : ℕ) (f : Form) : Prop :=
  Third ⟨1,1⟩ f d ∨ Physical ⟨1,1⟩ f d ∨
  (f.constant%2304=1108 ∧ f.slope%2304=0 ∧ Fits ⟨1,1⟩ f cost d)

instance (d : ℕ) (f : Form) : Decidable (Ticket d f) := by unfold Ticket;infer_instance

def Checks (d : ℕ) (x y : Form) (hs : List Hop) : Prop :=
  (hs.all fun h => decide h.Valid)=true ∧ (hs.all fun h => decide (Ticket d h.form))=true ∧
  chainOK x hs y=true

instance (d : ℕ) (x y : Form) (hs : List Hop) : Decidable (Checks d x y hs) := by
  unfold Checks
  infer_instance

theorem walk (inv : Inv P) (pool : Pool P R) (t : ℕ) (a : Checks d x y hs)
    (cash : coin*(d*(t+1)) < R) : P (value x t) ↔ P (value y t) := by
  obtain ⟨valid,prices,wire⟩:=a
  refine chain_sound inv t hs x y valid wire ?_
  intro g mem
  have room : coin*(d*value ⟨1,1⟩ t) < R := by
    simpa only [value,one_mul,Nat.add_comm 1] using cash
  rcases of_decide_eq_true (List.all_eq_true.mp prices g mem) with ok|ok|⟨r,s,h⟩
  · exact PowerEven224.third inv pool ok t room
  · exact PowerEven224.physical inv pool ok t room
  exact PowerEven224.four inv pool (mod_val g.form t _ _ r s) (spend h t room)

abbrev d5 : ℕ := 2^132-1
abbrev d6 : ℕ := 2^125-1

def neg5 : List Hop := [
  ⟨⟨7048756,7077888⟩,false,18,18⟩,
  ⟨⟨7217926066,7247757312⟩,false,28,28⟩,
  ⟨⟨190316404,191102976⟩,true,18,18⟩,
  ⟨⟨676680562,679477248⟩,false,23,23⟩,
  ⟨⟨2706723316,2717908992⟩,true,25,25⟩,
  ⟨⟨2349586,2359296⟩,true,18,18⟩,
  ⟨⟨1202992786,1207959552⟩,true,27,27⟩,
  ⟨⟨253756306,254803968⟩,true,20,20⟩,
  ⟨⟨601496434,603979776⟩,true,26,26⟩,
  ⟨⟨2706735538,2717908992⟩,true,25,25⟩,
  ⟨⟨676683892,679477248⟩,true,23,23⟩,
  ⟨⟨150373810,150994944⟩,false,24,24⟩,
  ⟨⟨761267602,764411904⟩,false,20,20⟩,
  ⟨⟨32480750962,32614907904⟩,false,27,27⟩,
  ⟨⟨37593460,37748736⟩,true,22,22⟩,
  ⟨⟨220276,221184⟩,true,13,13⟩,
  ⟨⟨75191860,75497472⟩,false,23,23⟩,
  ⟨⟨21655255474,21743271936⟩,false,28,28⟩,
  ⟨⟨1353453490,1358954496⟩,true,24,24⟩,
  ⟨⟨601531444,603979776⟩,false,26,26⟩,
  ⟨⟨22582900,22674816⟩,true,7,7⟩,
  ⟨⟨3609189298,3623878656⟩,false,27,27⟩,
  ⟨⟨10827570610,10871635968⟩,true,27,27⟩,
  ⟨⟨1804595122,1811939328⟩,true,26,26⟩,
  ⟨⟨293716,294912⟩,true,15,15⟩,
  ⟨⟨18811252,18874368⟩,false,21,21⟩,
  ⟨⟨21670562674,21743271936⟩,true,28,28⟩,
  ⟨⟨3527092,3538944⟩,false,17,17⟩,
  ⟨⟨3611742130,3623878656⟩,false,27,27⟩,
  ⟨⟨338600818,339738624⟩,true,22,22⟩,
  ⟨⟨14446970002,14495514624⟩,true,29,29⟩,
  ⟨⟨1142777908,1146617856⟩,true,19,19⟩,
  ⟨⟨146962,147456⟩,true,14,14⟩,
  ⟨⟨300987442,301989888⟩,false,25,25⟩,
  ⟨⟨32506643890,32614907904⟩,false,27,27⟩,
  ⟨⟨13713740722,13759414272⟩,true,21,21⟩,
  ⟨⟨43342189426,43486543872⟩,true,29,29⟩,
  ⟨⟨451481140,452984832⟩,true,24,24⟩,
  ⟨⟨4703122,4718592⟩,false,19,19⟩,
  ⟨⟨2407998772,2415919104⟩,true,28,28⟩,
  ⟨⟨75249586,75497472⟩,false,23,23⟩,
  ⟨⟨601996690,603979776⟩,false,26,26⟩,
  ⟨⟨32507823250,32614907904⟩,false,27,27⟩,
  ⟨⟨507934738,509607936⟩,true,21,21⟩,
  ⟨⟨4815973810,4831838208⟩,false,29,29⟩,
  ⟨⟨1203997618,1207959552⟩,true,27,27⟩,
  ⟨⟨4815990802,4831838208⟩,true,29,29⟩,
  ⟨⟨1763668,1769472⟩,true,16,16⟩,
  ⟨⟨28223794,28311552⟩,false,20,20⟩,
  ⟨⟨9633716146,9663676416⟩,false,30,30⟩,
  ⟨⟨992242,995328⟩,true,12,12⟩,
  ⟨⟨301054834,301989888⟩,true,25,25⟩,
  ⟨⟨225792370,226492416⟩,false,23,23⟩,
  ⟨⟨3612676978,3623878656⟩,false,27,27⟩,
  ⟨⟨28901417842,28991029248⟩,true,30,30⟩,
  ⟨⟨2408451508,2415919104⟩,true,28,28⟩,
  ⟨⟨7225354162,7247757312⟩,false,28,28⟩,
  ⟨⟨37632052,37748736⟩,true,22,22⟩,
  ⟨⟨428654386,429981696⟩,false,16,16⟩,
  ⟨⟨14450768434,14495514624⟩,false,29,29⟩,
  ⟨⟨9408052,9437184⟩,true,20,20⟩]

theorem neg5_ok : Checks d5 ⟨242,243⟩ ⟨728,729⟩ neg5 := by decide +kernel

def pos5 : List Hop := [
  ⟨⟨1183060,1179648⟩,false,17,17⟩,
  ⟨⟨605726866,603979776⟩,true,26,26⟩,
  ⟨⟨16354626418,16307453952⟩,true,26,26⟩,
  ⟨⟨4845815218,4831838208⟩,true,29,29⟩,
  ⟨⟨887284,884736⟩,false,15,15⟩,
  ⟨⟨170358994,169869312⟩,false,21,21⟩,
  ⟨⟨7268650354,7247757312⟩,false,28,28⟩,
  ⟨⟨29074601458,28991029248⟩,true,30,30⟩,
  ⟨⟨4599692722,4586471424⟩,true,21,21⟩,
  ⟨⟨49063389490,48922361856⟩,true,26,26⟩,
  ⟨⟨1211441716,1207959552⟩,true,27,27⟩,
  ⟨⟨332722,331776⟩,false,12,12⟩,
  ⟨⟨56784052,56623104⟩,false,21,21⟩,
  ⟨⟨1533169396,1528823808⟩,false,21,21⟩,
  ⟨⟨574938514,573308928⟩,false,18,18⟩,
  ⟨⟨29073433906,28991029248⟩,false,30,30⟩,
  ⟨⟨71867314,71663616⟩,true,15,15⟩,
  ⟨⟨2366002,2359296⟩,true,18,18⟩,
  ⟨⟨9463348,9437184⟩,false,20,20⟩,
  ⟨⟨9690468274,9663676416⟩,false,30,30⟩,
  ⟨⟨908481394,905969664⟩,true,25,25⟩,
  ⟨⟨4088167156,4076863488⟩,false,24,24⟩,
  ⟨⟨574898482,573308928⟩,false,18,18⟩,
  ⟨⟨170340274,169869312⟩,true,21,21⟩,
  ⟨⟨19380976498,19327352832⟩,false,31,31⟩,
  ⟨⟨75706930,75497472⟩,true,23,23⟩,
  ⟨⟨5323060,5308416⟩,false,16,16⟩,
  ⟨⟨95815090,95551488⟩,true,17,17⟩,
  ⟨⟨1816939828,1811939328⟩,false,26,26⟩,
  ⟨⟨5052754,5038848⟩,true,8,8⟩,
  ⟨⟨151411636,150994944⟩,false,24,24⟩,
  ⟨⟨21803275666,21743271936⟩,true,28,28⟩,
  ⟨⟨75705778,75497472⟩,false,23,23⟩,
  ⟨⟨75705202,75497472⟩,false,23,23⟩,
  ⟨⟨908462386,905969664⟩,false,25,25⟩,
  ⟨⟨2422566388,2415919104⟩,true,28,28⟩,
  ⟨⟨56778868,56623104⟩,true,21,21⟩,
  ⟨⟨1774324,1769472⟩,false,16,16⟩,
  ⟨⟨8982514,8957952⟩,false,12,12⟩,
  ⟨⟨2044020916,2038431744⟩,false,23,23⟩,
  ⟨⟨1211271634,1207959552⟩,true,27,27⟩,
  ⟨⟨7097266,7077888⟩,false,18,18⟩,
  ⟨⟨7267609522,7247757312⟩,false,28,28⟩,
  ⟨⟨1816902388,1811939328⟩,true,26,26⟩,
  ⟨⟨151408756,150994944⟩,true,24,24⟩,
  ⟨⟨2422540468,2415919104⟩,false,28,28⟩,
  ⟨⟨56778292,56623104⟩,true,21,21⟩,
  ⟨⟨2362708,2359296⟩,false,18,18⟩,
  ⟨⟨1209706642,1207959552⟩,true,27,27⟩,
  ⟨⟨32662080370,32614907904⟩,true,27,27⟩,
  ⟨⟨9677653426,9663676416⟩,true,30,30⟩,
  ⟨⟨1772020,1769472⟩,false,16,16⟩,
  ⟨⟨340228306,339738624⟩,false,22,22⟩,
  ⟨⟨14516407666,14495514624⟩,false,29,29⟩,
  ⟨⟨97985751346,97844723712⟩,true,27,27⟩,
  ⟨⟨2419401268,2415919104⟩,true,28,28⟩,
  ⟨⟨664498,663552⟩,false,13,13⟩,
  ⟨⟨37802386,37748736⟩,false,22,22⟩,
  ⟨⟨77419287442,77309411328⟩,false,33,33⟩,
  ⟨⟨29032232338,28991029248⟩,false,30,30⟩,
  ⟨⟨58064464306,57982058496⟩,false,31,31⟩,
  ⟨⟨143530930,143327232⟩,true,16,16⟩,
  ⟨⟨4725298,4718592⟩,true,19,19⟩,
  ⟨⟨18900532,18874368⟩,false,21,21⟩,
  ⟨⟨19354144690,19327352832⟩,false,31,31⟩,
  ⟨⟨1209634066,1207959552⟩,false,27,27⟩,
  ⟨⟨340209586,339738624⟩,true,22,22⟩,
  ⟨⟨38708329330,38654705664⟩,false,32,32⟩,
  ⟨⟨151204402,150994944⟩,true,24,24⟩,
  ⟨⟨10631476,10616832⟩,false,17,17⟩,
  ⟨⟨645862258,644972544⟩,false,15,15⟩,
  ⟨⟨226804852,226492416⟩,true,23,23⟩,
  ⟨⟨15947218,15925248⟩,true,16,16⟩,
  ⟨⟨151203250,150994944⟩,false,24,24⟩,
  ⟨⟨151202674,150994944⟩,false,24,24⟩,
  ⟨⟨4082472370,4076863488⟩,true,24,24⟩,
  ⟨⟨113401972,113246208⟩,true,22,22⟩,
  ⟨⟨3543796,3538944⟩,false,17,17⟩,
  ⟨⟨19353855538,19327352832⟩,true,31,31⟩,
  ⟨⟨37800370,37748736⟩,false,22,22⟩,
  ⟨⟨604805428,603979776⟩,false,26,26⟩,
  ⟨⟨3628828594,3623878656⟩,false,27,27⟩,
  ⟨⟨29030628754,28991029248⟩,false,30,30⟩,
  ⟨⟨5443242418,5435817984⟩,false,26,26⟩,
  ⟨⟨29030626162,28991029248⟩,true,30,30⟩,
  ⟨⟨23920498,23887872⟩,true,15,15⟩,
  ⟨⟨62290,62208⟩,false,8,8⟩,
  ⟨⟨56697778,56623104⟩,true,21,21⟩,
  ⟨⟨2362258,2359296⟩,false,18,18⟩,
  ⟨⟨85041298,84934656⟩,true,20,20⟩,
  ⟨⟨18898066,18874368⟩,true,21,21⟩,
  ⟨⟨1209471922,1207959552⟩,false,27,27⟩,
  ⟨⟨107630002,107495424⟩,false,14,14⟩,
  ⟨⟨2040983668,2038431744⟩,false,23,23⟩,
  ⟨⟨21260242,21233664⟩,false,18,18⟩,
  ⟨⟨1360655506,1358954496⟩,false,24,24⟩,
  ⟨⟨2418942898,2415919104⟩,true,28,28⟩,
  ⟨⟨77406257458,77309411328⟩,false,33,33⟩,
  ⟨⟨885844,884736⟩,true,15,15⟩]

theorem pos5_ok : Checks d5 ⟨244,243⟩ ⟨730,729⟩ pos5 := by decide +kernel

def neg6 : List Hop := [
  ⟨⟨21204532,21233664⟩,false,18,18⟩,
  ⟨⟨21713440690,21743271936⟩,false,28,28⟩,
  ⟨⟨2290089394,2293235712⟩,true,20,20⟩,
  ⟨⟨38601671986,38654705664⟩,false,32,32⟩,
  ⟨⟨77203354546,77309411328⟩,true,33,33⟩,
  ⟨⟨7068178,7077888⟩,true,18,18⟩,
  ⟨⟨32570197426,32614907904⟩,true,27,27⟩,
  ⟨⟨19300857778,19327352832⟩,true,31,31⟩,
  ⟨⟨662644,663552⟩,true,13,13⟩,
  ⟨⟨339283378,339738624⟩,true,22,22⟩,
  ⟨⟨9650728306,9663676416⟩,false,30,30⟩,
  ⟨⟨28273618,28311552⟩,true,20,20⟩,
  ⟨⟨9160653682,9172942848⟩,true,22,22⟩,
  ⟨⟨143135218,143327232⟩,true,16,16⟩,
  ⟨⟨301585330,301989888⟩,true,25,25⟩,
  ⟨⟨1118260,1119744⟩,false,9,9⟩,
  ⟨⟨589042,589824⟩,true,16,16⟩,
  ⟨⟨37698994,37748736⟩,false,22,22⟩,
  ⟨⟨9424756,9437184⟩,true,20,20⟩,
  ⟨⟨2650834,2654208⟩,false,15,15⟩,
  ⟨⟨38605571506,38654705664⟩,false,32,32⟩,
  ⟨⟨603211186,603979776⟩,true,26,26⟩,
  ⟨⟨1809633682,1811939328⟩,false,26,26⟩,
  ⟨⟨226204210,226492416⟩,true,23,23⟩,
  ⟨⟨9425170,9437184⟩,false,20,20⟩,
  ⟨⟨9651374002,9663676416⟩,false,30,30⟩,
  ⟨⟨7238530450,7247757312⟩,true,28,28⟩,
  ⟨⟨28275508,28311552⟩,true,20,20⟩,
  ⟨⟨15905170,15925248⟩,false,16,16⟩,
  ⟨⟨127241362,127401984⟩,true,19,19⟩,
  ⟨⟨14477240242,14495514624⟩,true,29,29⟩,
  ⟨⟨1809654706,1811939328⟩,false,26,26⟩,
  ⟨⟨1988146,1990656⟩,true,13,13⟩,
  ⟨⟨7238638450,7247757312⟩,false,28,28⟩,
  ⟨⟨47715634,47775744⟩,true,16,16⟩,
  ⟨⟨2714489650,2717908992⟩,false,25,25⟩,
  ⟨⟨1206439858,1207959552⟩,true,27,27⟩,
  ⟨⟨1178164,1179648⟩,true,17,17⟩,
  ⟨⟨1206670258,1207959552⟩,false,27,27⟩,
  ⟨⟨509063986,509607936⟩,false,21,21⟩,
  ⟨⟨7240021138,7247757312⟩,true,28,28⟩,
  ⟨⟨301667122,301989888⟩,false,25,25⟩,
  ⟨⟨38613386674,38654705664⟩,false,32,32⟩,
  ⟨⟨254531602,254803968⟩,true,20,20⟩,
  ⟨⟨14480020882,14495514624⟩,true,29,29⟩,
  ⟨⟨2982772,2985984⟩,false,12,12⟩,
  ⟨⟨10859941810,10871635968⟩,true,27,27⟩,
  ⟨⟨9427060,9437184⟩,true,20,20⟩,
  ⟨⟨18854866,18874368⟩,false,21,21⟩,
  ⟨⟨28961068978,28991029248⟩,false,30,30⟩,
  ⟨⟨2982898,2985984⟩,true,12,12⟩,
  ⟨⟨905034610,905969664⟩,true,25,25⟩,
  ⟨⟨115844729266,115964116992⟩,false,32,32⟩,
  ⟨⟨2290874770,2293235712⟩,true,20,20⟩,
  ⟨⟨63635410,63700992⟩,true,18,18⟩,
  ⟨⟨4072666546,4076863488⟩,true,24,24⟩,
  ⟨⟨150839506,150994944⟩,true,24,24⟩,
  ⟨⟨1288617778,1289945088⟩,false,16,16⟩,
  ⟨⟨43441797682,43486543872⟩,false,29,29⟩,
  ⟨⟨28282420,28311552⟩,true,20,20⟩]

theorem neg6_ok : Checks d6 ⟨728,729⟩ ⟨2186,2187⟩ neg6 := by decide +kernel

def pos6 : List Hop := [
  ⟨⟨151150132,150994944⟩,false,24,24⟩,
  ⟨⟨16324214194,16307453952⟩,false,26,26⟩,
  ⟨⟨1813801618,1811939328⟩,true,26,26⟩,
  ⟨⟨29020825522,28991029248⟩,false,30,30⟩,
  ⟨⟨95649652,95551488⟩,false,17,17⟩,
  ⟨⟨382598578,382205952⟩,true,19,19⟩,
  ⟨⟨3627601714,3623878656⟩,true,27,27⟩,
  ⟨⟨83026,82944⟩,false,10,10⟩,
  ⟨⟨75572146,75497472⟩,true,23,23⟩,
  ⟨⟨18891316,18874368⟩,false,21,21⟩,
  ⟨⟨31879090,31850496⟩,true,17,17⟩,
  ⟨⟨906786226,905969664⟩,true,25,25⟩,
  ⟨⟨113349106,113246208⟩,false,22,22⟩,
  ⟨⟨7254342514,7247757312⟩,false,28,28⟩,
  ⟨⟨2418113458,2415919104⟩,false,28,28⟩,
  ⟨⟨226698130,226492416⟩,false,23,23⟩,
  ⟨⟨58034719666,57982058496⟩,true,31,31⟩,
  ⟨⟨116069439988,115964116992⟩,true,32,32⟩,
  ⟨⟨2418113332,2415919104⟩,true,28,28⟩,
  ⟨⟨302145076,301989888⟩,false,25,25⟩,
  ⟨⟨21754445428,21743271936⟩,false,28,28⟩,
  ⟨⟨154698276916,154618822656⟩,true,34,34⟩,
  ⟨⟨29005927858,28991029248⟩,false,30,30⟩,
  ⟨⟨191201140,191102976⟩,false,18,18⟩,
  ⟨⟨154698248692,154618822656⟩,false,34,34⟩,
  ⟨⟨165970,165888⟩,false,11,11⟩,
  ⟨⟨151069618,150994944⟩,true,24,24⟩,
  ⟨⟨37765684,37748736⟩,false,22,22⟩,
  ⟨⟨63729586,63700992⟩,true,18,18⟩,
  ⟨⟨1812755890,1811939328⟩,true,26,26⟩,
  ⟨⟨604254772,603979776⟩,true,26,26⟩]

theorem pos6_ok : Checks d6 ⟨730,729⟩ ⟨2188,2187⟩ pos6 := by decide +kernel

theorem fifth (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*2^651*w ≤ R) :
    (P (243*w-1) ↔ P (729*w-1)) ∧ (P (1+243*w) ↔ P (1+729*w)) := by
  have room : coin*(d5*w) < R := by
    rw [←Nat.mul_assoc coin]
    exact (Nat.mul_lt_mul_of_pos_right (by decide +kernel : coin*d5 < K*2^651) wp).trans_le cash
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
  have a:=walk inv pool t neg5_ok room
  have b:=walk inv pool t pos5_ok room
  dsimp [value] at a b
  rw [show 243*(t+1)-1=242+243*t by omega,show 729*(t+1)-1=728+729*t by omega,
    show 1+243*(t+1)=244+243*t by omega,show 1+729*(t+1)=730+729*t by omega]
  exact ⟨a,b⟩

theorem sixth (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*2^644*w ≤ R) :
    (P (729*w-1) ↔ P (2187*w-1)) ∧ (P (1+729*w) ↔ P (1+2187*w)) := by
  have room : coin*(d6*w) < R := by
    rw [←Nat.mul_assoc coin]
    exact (Nat.mul_lt_mul_of_pos_right (by decide +kernel : coin*d6 < K*2^644) wp).trans_le cash
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
  have a:=walk inv pool t neg6_ok room
  have b:=walk inv pool t pos6_ok room
  dsimp [value] at a b
  rw [show 729*(t+1)-1=728+729*t by omega,show 2187*(t+1)-1=2186+2187*t by omega,
    show 1+729*(t+1)=730+729*t by omega,show 1+2187*(t+1)=2188+2187*t by omega]
  exact ⟨a,b⟩

theorem climb (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : fee*w ≤ R) :
    (P (729*w-1) ↔ P (177147*w-1)) ∧ (P (1+729*w) ↔ P (1+177147*w)) := by
  have room : K*2^644*(3^4*w) ≤ R := by
    rw [←Nat.mul_assoc (K*2^644)]
    exact (Nat.mul_le_mul_right _ (by decide +kernel : K*2^644*3^4 ≤ fee)).trans cash
  have ready (v : ℕ) (p : 0 < v) (l : 2^0*v ≤ 3^4*w) :
      (P (729*v-1) ↔ P (2187*v-1)) ∧ (P (1+729*v) ↔ P (1+2187*v)) := by
    rw [pow_zero,one_mul] at l
    exact sixth inv pool p ((Nat.mul_le_mul_left _ l).trans room)
  have test : 2^0*(3^4*w) ≤ 3^4*w := by rw [pow_zero,one_mul]
  have left:=stretch (A:=fun z => P (z-1)) (m:=729) (d:=0) (i:=4)
    (fun v p l => (ready v p l).1) wp test
  have right:=stretch (A:=fun z => P (1+z)) (m:=729) (d:=0) (i:=4)
    (fun v p l => (ready v p l).2) wp test
  rw [←Nat.mul_assoc (729*3)] at left right
  exact ⟨left,right⟩

theorem offer : Offer fee := by
  intro P R w inv pool wp cash
  have low : K*(2^602*w) ≤ R := by
    rw [←Nat.mul_assoc K]
    exact (Nat.mul_le_mul_right _ (by decide +kernel : K*2^602 ≤ fee)).trans cash
  obtain ⟨v,p,u,l,m,h⟩:=PowerAnchorSigns.eleven inv pool wp low
  obtain ⟨a,b⟩:=climb inv pool wp cash
  obtain ⟨c,d⟩:=fifth inv pool wp cash
  refine ⟨v,p,u,l,c.trans (a.trans m),?_⟩
  rw [Nat.add_comm (243*w)]
  exact d.trans (b.trans h)

theorem necessary (q : Origin old b n) :
    7*old b < 6*(fee*n) := Row314SignInterval.necessary offer q

theorem unmarked (q : Origin old b n) (eq : old b=L*b) :
    7*b < 6*(2^621*n) := Row314SignInterval.unmarked offer price.2.2.1 q eq

theorem interval (inv : Inv P) (pool : Pool P R) (p : 0 < u) (unit : u%3≠0)
    (cap : 6*(fee*u) ≤ 7*R) : P u ↔ P 1 :=
  Row314SignInterval.interval offer inv pool p unit cap

open PowerSignBudget (sound valid_extra)

/-- One interval works for units and nonunits. At four leaves the minus
comparison is taken an extra step so that the parameter is halved. -/
theorem all_inputs (inv : Inv P) (pool : Pool P R) (p : 0 < u)
    (room : 6*(fee*u) ≤ 7*R) : P u ↔ P 1 := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases unit : u%3≠0
    · exact interval inv pool p unit room
    have prior (n : ℕ) (np : 0 < n) (lt : n < u) : P n ↔ P 1 :=
      ih n lt np ((Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left fee lt.le)).trans room)
    by_cases ev : u%2=0
    · have a:=inv u
      rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr ev)] at a
      exact a.trans (prior _ (by omega) (by omega))
    by_cases lo : u%4=1
    · have a:=inv u
      rw [OneFamilyRetainedSource.step_odd (show u%2=1 by omega)] at a
      have b:=inv ((3*u+1)/2)
      rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega : ((3*u+1)/2)%2=0))] at b
      exact a.trans (b.trans (prior _ (by omega) (by omega)))
    have rt:=sound valid_extra (u/12)
    rw [show value ⟨3,12⟩ (u/12)=u by dsimp [value];omega] at rt
    obtain ⟨v,vp,lt,o|⟨small,hits⟩⟩:=rt
    · exact (o.labels inv).trans (prior v vp lt)
    have cash : fee*v ≤ R := by
      have a:=Nat.mul_le_mul_left fee small.le
      rw [Nat.mul_left_comm fee 7,Nat.mul_left_comm fee 6] at a
      exact Nat.le_of_mul_le_mul_left (a.trans room) (by decide : 0 < 7)
    obtain ⟨z,zp,_,le,left,right⟩:=offer inv pool vp cash
    have e:=prior z zp (le.trans_lt lt)
    rcases hits with h|h|h
    · exact (h.labels inv).trans (left.trans e)
    · exact (h.labels inv).trans (right.trans e)
    have j:=(fifth inv pool vp cash).1
    exact (h.labels inv).trans (j.symm.trans (left.trans e))

theorem small (inv : Inv P) (pool : Pool P R) (p : 0 < u) (cap : 2^980*u ≤ R) :
    P u ↔ P 1 := by
  apply all_inputs inv pool p
  have le := (Nat.mul_le_mul_right u price.2.1).trans cap
  exact (Nat.mul_le_mul_left 6 le).trans (Nat.mul_le_mul_right _ (by decide))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ h n w, Head h → Origin old (parent h) n → Window fee (parent h) n w → False) :=
  Row314SignInterval.open_steps_iff offer

#print axioms price
#print axioms walk
#print axioms neg5_ok
#print axioms pos5_ok
#print axioms neg6_ok
#print axioms pos6_ok
#print axioms fifth
#print axioms sixth
#print axioms climb
#print axioms offer
#print axioms necessary
#print axioms unmarked
#print axioms interval
#print axioms all_inputs
#print axioms small
#print axioms open_steps_iff
end CollatzConjecture.PowerSelective
