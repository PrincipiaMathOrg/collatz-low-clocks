import Collatz.Community.Ledger.PowerPrice224
import Collatz.Community.Ledger.Row314PhaseGraph

/-!
# Two direct climbs from the fifth ternary phase

All four chains spend against one supply deadline. Each occurrence has
its own price and its own two shortcut clocks. The argument uses only
positive-integer affine forms on the parameter t = w − 1.
-/
namespace CollatzConjecture.PowerSignRise
open Row314Physical224 (Inv Supply)
open ThreeHeightSixGateCertificates (value Form)
open AffineHelperChain (Hop chain_sound)
open Row314PhaseGraph (Valid live_at)
open ThreeLowPairRank (Q)
open PowerPrice224 (fourth)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 90000
set_option maxHeartbeats 61000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H w : ℕ} {x y : Form} {hs : List Hop}

def Rate (q : ℕ) (f : Form) : Prop :=
  q*f.constant < 2^115 ∧ q*f.slope ≤ 2^115

instance (q : ℕ) (f : Form) : Decidable (Rate q f) := by unfold Rate;infer_instance

def Good (f : Form) : Prop :=
  (f.constant%288=82 ∧ f.slope%288=0) ∨
  (f.constant%576=244 ∧ f.slope%576=0 ∧ Rate (2^77) f) ∨
  (f.constant%2304=1108 ∧ f.slope%2304=0 ∧ Rate (2^93) f) ∨
  (f.constant%1152=1108 ∧ f.slope%1152=0 ∧ Rate (2^97) f)

instance (f : Form) : Decidable (Good f) := by unfold Good;infer_instance

def Checks (x y : Form) (hs : List Hop) : Prop :=
  Valid 115 x y hs ∧ (hs.all fun h => decide (Good h.form))=true

instance (x y : Form) (hs : List Hop) : Decidable (Checks x y hs) := by
  unfold Checks
  infer_instance

theorem spend {q t : ℕ} (r : Rate q x) (room : 2^115*(t+1) ≤ H) :
    q*value x t < H := by
  refine lt_of_lt_of_le ?_ room
  rw [value,Nat.mul_add,←Nat.mul_assoc q x.slope,Nat.mul_succ,Nat.add_comm (2^115*t)]
  exact Nat.add_lt_add_of_lt_of_le r.1 (Nat.mul_le_mul_right _ r.2)

theorem use_gate (inv : Inv P) (stock : Supply P H) (t : ℕ)
    (fit : Row314PhaseGraph.Fits 115 x) (ok : Good x) (room : 2^115*(t+1) ≤ H) :
    Q P (value x t) := by
  rcases ok with ⟨a,b⟩|⟨a,b,h⟩|⟨a,b,h⟩|⟨a,b,h⟩
  · have r : Rate 1 x := by unfold Rate;simpa only [one_mul] using fit.2
    exact stock _ (live_at fit.1 t) (mod_val x t _ _ a b) (by simpa using spend r room)
  · have k:=mod_val x t _ _ a b
    exact Row314Physical224.three inv stock (.inl (by omega)) (.inl ⟨by omega,by omega⟩)
      (by omega) (spend h room)
  · have k:=mod_val x t _ _ a b
    apply PowerPrice224.four inv stock (by omega)
    rw [fourth,ite_eq_left k]
    exact spend h room
  apply PowerPrice224.four inv stock (mod_val x t _ _ a b)
  have lo : fourth (value x t) ≤ 2^97 := by unfold fourth;split <;> decide +kernel
  exact (Nat.mul_le_mul_right _ lo).trans_lt (spend h room)

theorem walk (inv : Inv P) (stock : Supply P H) (t : ℕ)
    (test : Checks x y hs) (room : 2^115*(t+1) ≤ H) :
    P (value x t) ↔ P (value y t) := by
  obtain ⟨⟨a,b,c⟩,q⟩:=test
  refine chain_sound inv t hs x y a c ?_
  intro h mem
  exact use_gate inv stock t (of_decide_eq_true (List.all_eq_true.mp b h mem))
    (of_decide_eq_true (List.all_eq_true.mp q h mem)) room

def neg5 : List Hop := [
  ⟨⟨7048756,7077888⟩,false,18,18⟩,
  ⟨⟨7217926066,7247757312⟩,false,28,28⟩,
  ⟨⟨190316404,191102976⟩,true,18,18⟩,
  ⟨⟨676680562,679477248⟩,false,23,23⟩,
  ⟨⟨2706723316,2717908992⟩,true,25,25⟩,
  ⟨⟨2349586,2359296⟩,true,18,18⟩,
  ⟨⟨761269042,764411904⟩,false,20,20⟩,
  ⟨⟨3045076084,3057647616⟩,false,22,22⟩,
  ⟨⟨12180304180,12230590464⟩,false,24,24⟩,
  ⟨⟨2030050612,2038431744⟩,false,23,23⟩,
  ⟨⟨1202992948,1207959552⟩,true,27,27⟩,
  ⟨⟨84585268,84934656⟩,false,20,20⟩,
  ⟨⟨1522534834,1528823808⟩,true,21,21⟩,
  ⟨⟨1522535122,1528823808⟩,true,21,21⟩,
  ⟨⟨9623925748,9663676416⟩,true,30,30⟩,
  ⟨⟨37593460,37748736⟩,true,22,22⟩,
  ⟨⟨220276,221184⟩,true,13,13⟩,
  ⟨⟨75191860,75497472⟩,false,23,23⟩,
  ⟨⟨8120720818,8153726976⟩,true,25,25⟩,
  ⟨⟨84590866,84934656⟩,true,20,20⟩,
  ⟨⟨14436841780,14495514624⟩,true,29,29⟩,
  ⟨⟨601531444,603979776⟩,false,26,26⟩,
  ⟨⟨22582900,22674816⟩,true,7,7⟩,
  ⟨⟨3609189298,3623878656⟩,false,27,27⟩,
  ⟨⟨10827570610,10871635968⟩,true,27,27⟩,
  ⟨⟨1804595122,1811939328⟩,true,26,26⟩,
  ⟨⟨293716,294912⟩,true,15,15⟩,
  ⟨⟨372052,373248⟩,false,9,9⟩,
  ⟨⟨2709201106,2717908992⟩,false,25,25⟩,
  ⟨⟨903066994,905969664⟩,true,25,25⟩,
  ⟨⟨37627444,37748736⟩,false,22,22⟩,
  ⟨⟨10836703954,10871635968⟩,true,27,27⟩,
  ⟨⟨7224469300,7247757312⟩,true,28,28⟩,
  ⟨⟨677294002,679477248⟩,true,23,23⟩,
  ⟨⟨225764722,226492416⟩,false,23,23⟩,
  ⟨⟨2709176626,2717908992⟩,false,25,25⟩,
  ⟨⟨19265256244,19327352832⟩,true,31,31⟩,
  ⟨⟨1175860,1179648⟩,true,17,17⟩,
  ⟨⟨13780,13824⟩,true,9,9⟩]

theorem neg5_ok : Checks ⟨242,243⟩ ⟨728,729⟩ neg5 := by decide +kernel

def pos5 : List Hop := [
  ⟨⟨1183060,1179648⟩,false,17,17⟩,
  ⟨⟨605726866,603979776⟩,true,26,26⟩,
  ⟨⟨16354626418,16307453952⟩,true,26,26⟩,
  ⟨⟨4845815218,4831838208⟩,true,29,29⟩,
  ⟨⟨2422896562,2415919104⟩,false,28,28⟩,
  ⟨⟨14537379700,14495514624⟩,true,29,29⟩,
  ⟨⟨4599715762,4586471424⟩,false,21,21⟩,
  ⟨⟨255539764,254803968⟩,true,20,20⟩,
  ⟨⟨4732210,4718592⟩,false,19,19⟩,
  ⟨⟨302861458,301989888⟩,false,25,25⟩,
  ⟨⟨37857682,37748736⟩,true,22,22⟩,
  ⟨⟨332722,331776⟩,false,12,12⟩,
  ⟨⟨302847922,301989888⟩,false,25,25⟩,
  ⟨⟨2422783378,2415919104⟩,false,28,28⟩,
  ⟨⟨9691133428,9663676416⟩,false,30,30⟩,
  ⟨⟨842194,839808⟩,true,7,7⟩,
  ⟨⟨7268373172,7247757312⟩,false,28,28⟩,
  ⟨⟨10902559762,10871635968⟩,true,27,27⟩,
  ⟨⟨15970546,15925248⟩,true,16,16⟩,
  ⟨⟨151424434,150994944⟩,false,24,24⟩,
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
  ⟨⟨38710663156,38654705664⟩,false,32,32⟩,
  ⟨⟨21774747700,21743271936⟩,true,28,28⟩,
  ⟨⟨1814562226,1811939328⟩,false,26,26⟩,
  ⟨⟨6124147570,6115295232⟩,false,23,23⟩,
  ⟨⟨453640564,452984832⟩,true,24,24⟩,
  ⟨⟨664498,663552⟩,false,13,13⟩,
  ⟨⟨7087924,7077888⟩,false,18,18⟩,
  ⟨⟨151208884,150994944⟩,false,24,24⟩,
  ⟨⟨43548158260,43486543872⟩,false,29,29⟩,
  ⟨⟨4838684050,4831838208⟩,false,29,29⟩,
  ⟨⟨18901108,18874368⟩,true,21,21⟩,
  ⟨⟨18900532,18874368⟩,false,21,21⟩,
  ⟨⟨19354144690,19327352832⟩,false,31,31⟩,
  ⟨⟨1209634066,1207959552⟩,false,27,27⟩,
  ⟨⟨340209586,339738624⟩,true,22,22⟩,
  ⟨⟨38708329330,38654705664⟩,false,32,32⟩,
  ⟨⟨151204402,150994944⟩,true,24,24⟩,
  ⟨⟨226804276,226492416⟩,false,23,23⟩,
  ⟨⟨43546421044,43486543872⟩,true,29,29⟩,
  ⟨⟨24494861746,24461180928⟩,true,25,25⟩,
  ⟨⟨3061857682,3057647616⟩,true,22,22⟩,
  ⟨⟨382732210,382205952⟩,true,19,19⟩,
  ⟨⟨3543796,3538944⟩,false,17,17⟩,
  ⟨⟨1148190130,1146617856⟩,true,19,19⟩,
  ⟨⟨4082453812,4076863488⟩,false,24,24⟩,
  ⟨⟨9676927540,9663676416⟩,true,30,30⟩,
  ⟨⟨151201972,150994944⟩,false,24,24⟩,
  ⟨⟨302403700,301989888⟩,true,25,25⟩,
  ⟨⟨4838459572,4831838208⟩,false,29,29⟩,
  ⟨⟨113401396,113246208⟩,true,22,22⟩]

theorem pos5_ok : Checks ⟨244,243⟩ ⟨730,729⟩ pos5 := by decide +kernel

def neg6 : List Hop := [
  ⟨⟨31060,31104⟩,false,7,7⟩,
  ⟨⟨9423730,9437184⟩,false,20,20⟩,
  ⟨⟨2714037364,2717908992⟩,false,25,25⟩,
  ⟨⟨37694962,37748736⟩,true,22,22⟩,
  ⟨⟨993844,995328⟩,false,12,12⟩,
  ⟨⟨1809238132,1811939328⟩,true,26,26⟩,
  ⟨⟨1206158770,1207959552⟩,true,27,27⟩,
  ⟨⟨17889202,17915904⟩,true,13,13⟩,
  ⟨⟨588916,589824⟩,false,16,16⟩,
  ⟨⟨28268020,28311552⟩,true,20,20⟩,
  ⟨⟨71553970,71663616⟩,false,15,15⟩,
  ⟨⟨2713750516,2717908992⟩,false,25,25⟩,
  ⟨⟨603055666,603979776⟩,true,26,26⟩,
  ⟨⟨3975220,3981312⟩,true,14,14⟩,
  ⟨⟨745300,746496⟩,false,10,10⟩,
  ⟨⟨5427110098,5435817984⟩,false,26,26⟩,
  ⟨⟨1809036658,1811939328⟩,true,26,26⟩,
  ⟨⟨4824102034,4831838208⟩,false,29,29⟩,
  ⟨⟨14472306226,14495514624⟩,false,29,29⟩,
  ⟨⟨4824101746,4831838208⟩,false,29,29⟩,
  ⟨⟨10854226036,10871635968⟩,false,27,27⟩,
  ⟨⟨4070334772,4076863488⟩,true,24,24⟩,
  ⟨⟨301506292,301989888⟩,true,25,25⟩,
  ⟨⟨1206020404,1207959552⟩,false,27,27⟩,
  ⟨⟨2355508,2359296⟩,true,18,18⟩,
  ⟨⟨27604,27648⟩,true,10,10⟩,
  ⟨⟨93268,93312⟩,false,7,7⟩,
  ⟨⟨28298098,28311552⟩,false,20,20⟩,
  ⟨⟨9659087794,9663676416⟩,true,30,30⟩,
  ⟨⟨2984500,2985984⟩,false,12,12⟩,
  ⟨⟨5433116788,5435817984⟩,true,26,26⟩,
  ⟨⟨3622077874,3623878656⟩,true,27,27⟩,
  ⟨⟨53721010,53747712⟩,true,13,13⟩,
  ⟨⟨603674164,603979776⟩,false,26,26⟩,
  ⟨⟨5433067378,5435817984⟩,false,26,26⟩,
  ⟨⟨2414695924,2415919104⟩,false,28,28⟩,
  ⟨⟨2358100,2359296⟩,true,18,18⟩,
  ⟨⟨2984788,2985984⟩,false,12,12⟩,
  ⟨⟨21734564050,21743271936⟩,false,28,28⟩,
  ⟨⟨7244854642,7247757312⟩,true,28,28⟩,
  ⟨⟨4829899060,4831838208⟩,false,29,29⟩,
  ⟨⟨9433396,9437184⟩,true,20,20⟩,
  ⟨⟨110548,110592⟩,true,12,12⟩,
  ⟨⟨154610721460,154618822656⟩,false,34,34⟩,
  ⟨⟨2717766514,2717908992⟩,false,25,25⟩,
  ⟨⟨28989509554,28991029248⟩,true,30,30⟩,
  ⟨⟨28310068,28311552⟩,true,20,20⟩,
  ⟨⟨38652893236,38654705664⟩,false,32,32⟩,
  ⟨⟨110070153010,110075314176⟩,true,24,24⟩,
  ⟨⟨7077556,7077888⟩,true,18,18⟩,
  ⟨⟨1207906804,1207959552⟩,true,27,27⟩,
  ⟨⟨17915122,17915904⟩,true,13,13⟩,
  ⟨⟨4718386,4718592⟩,true,19,19⟩]

theorem neg6_ok : Checks ⟨728,729⟩ ⟨177146,177147⟩ neg6 := by decide +kernel

def pos6 : List Hop := [
  ⟨⟨1180756,1179648⟩,false,17,17⟩,
  ⟨⟨2720462482,2717908992⟩,false,25,25⟩,
  ⟨⟨21763699570,21743271936⟩,true,28,28⟩,
  ⟨⟨226705204,226492416⟩,true,23,23⟩,
  ⟨⟨10881852724,10871635968⟩,false,27,27⟩,
  ⟨⟨14509136818,14495514624⟩,false,29,29⟩,
  ⟨⟨21253618,21233664⟩,true,18,18⟩,
  ⟨⟨28337716,28311552⟩,false,20,20⟩,
  ⟨⟨29017821106,28991029248⟩,false,30,30⟩,
  ⟨⟨2720420722,2717908992⟩,true,25,25⟩,
  ⟨⟨9445906,9437184⟩,true,20,20⟩,
  ⟨⟨302267188,301989888⟩,false,25,25⟩,
  ⟨⟨5313268,5308416⟩,false,16,16⟩,
  ⟨⟨5440786354,5435817984⟩,false,26,26⟩,
  ⟨⟨7254379954,7247757312⟩,true,28,28⟩,
  ⟨⟨9672506290,9663676416⟩,false,30,30⟩,
  ⟨⟨29017512244,28991029248⟩,false,30,30⟩,
  ⟨⟨2418126004,2415919104⟩,true,28,28⟩,
  ⟨⟨453398644,452984832⟩,true,24,24⟩,
  ⟨⟨7254378676,7247757312⟩,false,28,28⟩,
  ⟨⟨170024500,169869312⟩,true,21,21⟩,
  ⟨⟨2360404,2359296⟩,false,18,18⟩,
  ⟨⟨9177252148,9172942848⟩,true,22,22⟩,
  ⟨⟨38672820532,38654705664⟩,false,32,32⟩,
  ⟨⟨75532852,75497472⟩,true,23,23⟩,
  ⟨⟨3625584436,3623878656⟩,false,27,27⟩,
  ⟨⟨1208528146,1207959552⟩,true,27,27⟩,
  ⟨⟨18883252,18874368⟩,true,21,21⟩,
  ⟨⟨37765684,37748736⟩,false,22,22⟩,
  ⟨⟨63729586,63700992⟩,true,18,18⟩,
  ⟨⟨1812755890,1811939328⟩,true,26,26⟩,
  ⟨⟨604254772,603979776⟩,true,26,26⟩,
  ⟨⟨604134964,603979776⟩,false,26,26⟩,
  ⟨⟨43497717364,43486543872⟩,false,29,29⟩,
  ⟨⟨36701198452,36691771392⟩,false,24,24⟩,
  ⟨⟨3624809716,3623878656⟩,true,27,27⟩,
  ⟨⟨5437212724,5435817984⟩,false,26,26⟩,
  ⟨⟨97869829042,97844723712⟩,true,27,27⟩,
  ⟨⟨453100978,452984832⟩,false,24,24⟩,
  ⟨⟨331858,331776⟩,false,12,12⟩,
  ⟨⟨302064562,301989888⟩,true,25,25⟩,
  ⟨⟨75514420,75497472⟩,false,23,23⟩,
  ⟨⟨127430578,127401984⟩,true,19,19⟩,
  ⟨⟨3624695218,3623878656⟩,true,27,27⟩,
  ⟨⟨1208234548,1207959552⟩,true,27,27⟩,
  ⟨⟨1208114740,1207959552⟩,false,27,27⟩,
  ⟨⟨86984261236,86973087744⟩,false,30,30⟩,
  ⟨⟨86984260498,86973087744⟩,false,30,30⟩,
  ⟨⟨77319342514,77309411328⟩,true,33,33⟩,
  ⟨⟨764510068,764411904⟩,false,20,20⟩,
  ⟨⟨28994752306,28991029248⟩,true,30,30⟩,
  ⟨⟨663634,663552⟩,false,13,13⟩,
  ⟨⟨604054450,603979776⟩,true,26,26⟩,
  ⟨⟨151011892,150994944⟩,false,24,24⟩,
  ⟨⟨2718213940,2717908992⟩,false,25,25⟩,
  ⟨⟨4077320626,4076863488⟩,false,24,24⟩,
  ⟨⟨77318079922,77309411328⟩,false,33,33⟩,
  ⟨⟨9438130,9437184⟩,false,20,20⟩,
  ⟨⟨226515250,226492416⟩,false,23,23⟩,
  ⟨⟨21745478836,21743271936⟩,false,28,28⟩,
  ⟨⟨906061618,905969664⟩,true,25,25⟩,
  ⟨⟨4831993396,4831838208⟩,false,29,29⟩,
  ⟨⟨521855286706,521838526464⟩,false,31,31⟩,
  ⟨⟨57983920786,57982058496⟩,true,31,31⟩,
  ⟨⟨927742732210,927712935936⟩,false,35,35⟩,
  ⟨⟨3623994802,3623878656⟩,false,27,27⟩,
  ⟨⟨2654290,2654208⟩,false,15,15⟩,
  ⟨⟨2415993778,2415919104⟩,true,28,28⟩,
  ⟨⟨38655118900,38654705664⟩,false,32,32⟩,
  ⟨⟨139315558834,139314069504⟩,false,18,18⟩,
  ⟨⟨3131064631090,3131031158784⟩,true,32,32⟩,
  ⟨⟨10871752114,10871635968⟩,false,27,27⟩,
  ⟨⟨7962706,7962624⟩,false,15,15⟩,
  ⟨⟨7247831986,7247757312⟩,true,28,28⟩,
  ⟨⟨57982333492,57982058496⟩,false,31,31⟩,
  ⟨⟨1207965106,1207959552⟩,false,27,27⟩,
  ⟨⟨301991284,301989888⟩,true,25,25⟩]

theorem pos6_ok : Checks ⟨730,729⟩ ⟨177148,177147⟩ pos6 := by decide +kernel

theorem fifth (inv : Inv P) (s : Supply P H) (wp : 0 < w) (room : 2^115*w ≤ H) :
    (P (243*w-1) ↔ P (729*w-1)) ∧ (P (1+243*w) ↔ P (1+729*w)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
  have a:=walk inv s t neg5_ok room
  have b:=walk inv s t pos5_ok room
  dsimp [value] at a b
  rw [show 243*(t+1)-1=242+243*t by omega,show 729*(t+1)-1=728+729*t by omega,
    show 1+243*(t+1)=244+243*t by omega,show 1+729*(t+1)=730+729*t by omega]
  exact ⟨a,b⟩

theorem sixth (inv : Inv P) (s : Supply P H) (wp : 0 < w) (room : 2^115*w ≤ H) :
    (P (729*w-1) ↔ P (177147*w-1)) ∧ (P (1+729*w) ↔ P (1+177147*w)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
  have a:=walk inv s t neg6_ok room
  have b:=walk inv s t pos6_ok room
  dsimp [value] at a b
  rw [show 729*(t+1)-1=728+729*t by omega,show 177147*(t+1)-1=177146+177147*t by omega,
    show 1+729*(t+1)=730+729*t by omega,show 1+177147*(t+1)=177148+177147*t by omega]
  exact ⟨a,b⟩

theorem earlier (inv : Inv P) (s : Supply P H) (wp : 0 < w) (room : 2^115*w ≤ H) :
    (P (243*w-1) ↔ P (177147*w-1)) ∧ (P (1+243*w) ↔ P (1+177147*w)) := by
  obtain ⟨a,b⟩:=fifth inv s wp room
  obtain ⟨c,d⟩:=sixth inv s wp room
  exact ⟨a.trans c,b.trans d⟩

#print axioms spend
#print axioms use_gate
#print axioms walk
#print axioms neg5_ok
#print axioms pos5_ok
#print axioms neg6_ok
#print axioms pos6_ok
#print axioms fifth
#print axioms sixth
#print axioms earlier
end CollatzConjecture.PowerSignRise
