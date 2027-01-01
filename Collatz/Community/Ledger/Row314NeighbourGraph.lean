import Collatz.Community.Ledger.HeavyLockShieldLinear
import Collatz.Community.Ledger.Row314NeighbourShield
import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.Ray40ChartClassSource

/- Exact requests on the binary class containing all ternary neighbours.
   Every survivor has a registered caller at the very same parameter. -/
namespace CollatzConjecture.Row314NeighbourGates

open ThreeHeightSixGateCertificates (Form Gate Avoids value)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314FootRank
open Row314CarrySix (Book Edge)
open Row314RebookCompSix (seeds)

set_option maxRecDepth 70000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 4096

/-- (Gate constant, gate slope, caller constant, caller slope). -/
def menu : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17881132789522,10567230160896,153474994,90699264),
   (56338607890,28991029248,176256946,90699264),
   (1048599957401362,855945643032576,111113650,90699264),
   (13967343841042,10567230160896,119882674,90699264),
   (68047499026,43486543872,15769522,10077696),
   (1182299942674,1174136684544,10147762,10077696),
   (1516071907090,880602513408,17350066,10077696),
   (367685463826,195689447424,18935218,10077696),
   (2269463539474,1174136684544,19478962,10077696),
   (131724603154,130459631616,10175410,10077696),
   (1470211026706,1320903770112,11216818,10077696),
   (1486705749778,1174136684544,12760498,10077696),
   (21625767442,16529940864,13184434,10077696),
   (516861123325714,285315214344192,2028466,1119744),
   (15176431954,8264970432,2056114,1119744),
   (50502594322,43486543872,1300402,1119744),
   (5042987794,4897760256,1152946,1119744),
   (544925511442,440301256704,336753586,272097792),
   (316969027137298,126806761930752,680141746,272097792),
   (3133682974256914,1141260857376768,747128242,272097792),
   (359237947780882,126806761930752,770841010,272097792),
   (274700106493714,126806761930752,589442482,272097792),
   (537046347538,521838526464,31114162,30233088),
   (370170687250,260919263232,42892210,30233088),
   (165393231634,110075314176,45426610,30233088),
   (488145379979026,285315214344192,51725746,30233088),
   (771497258770,440301256704,52974514,30233088),
   (6323375795986,3522410053632,54273970,30233088),
   (6526313000722,3522410053632,56015794,30233088),
   (6230707858,5509980288,34187698,30233088),
   (573488328466,391378894848,4922290,3359232),
   (92755816210,57982058496,5373874,3359232),
   (18004471570,9663676416,6258610,3359232),
   (182295228178,97844723712,6258610,3359232),
   (747434503954,391378894848,6415282,3359232),
   (443028696850,391378894848,3802546,3359232)]

def Request (b : ℕ) : Prop :=
  ∃ p ∈ menu, ∃ u : ℕ, b=p.1+p.2.1*u ∧ CheapSix (p.2.2.1+p.2.2.2*u)

def Registered (p : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ gs, CompanionBook gs ∧ seeds gs ≠ seeds b81_28 ∧
    Book ⟨p.2.2.1,p.2.2.2⟩ gs ∧ ∃ g ∈ gs, g.form.constant=p.1 ∧ g.form.slope=p.2.1

theorem registered (p) (mem : p ∈ menu) : Registered p := by
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨b19683_13623,.of19683_13623,by decide +kernel,.b19683_13623,b19683_13623[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b19683_18567,.of19683_18567,by decide +kernel,.b19683_18567,b19683_18567[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b19683_4430,.of19683_4430,by decide +kernel,.b19683_4430,b19683_4430[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b19683_6333,.of19683_6333,by decide +kernel,.b19683_6333,b19683_6333[4]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b2187_1235,.of2187_1235,by decide +kernel,.b2187_1235,b2187_1235[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b2187_15,.of2187_15,by decide +kernel,.b2187_15,b2187_15[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b2187_1578,.of2187_1578,by decide +kernel,.b2187_1578,b2187_1578[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b2187_1922,.of2187_1922,by decide +kernel,.b2187_1922,b2187_1922[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b2187_2040,.of2187_2040,by decide +kernel,.b2187_2040,b2187_2040[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b2187_21,.of2187_21,by decide +kernel,.b2187_21,b2187_21[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b2187_247,.of2187_247,by decide +kernel,.b2187_247,b2187_247[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b2187_582,.of2187_582,by decide +kernel,.b2187_582,b2187_582[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b2187_674,.of2187_674,by decide +kernel,.b2187_674,b2187_674[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b243_197,.of243_197,by decide +kernel,.b243_197,b243_197[17]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b243_203,.of243_203,by decide +kernel,.b243_203,b243_203[4]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b243_39,.of243_39,by decide +kernel,.b243_39,b243_39[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b243_7,.of243_7,by decide +kernel,.b243_7,b243_7[10]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b59049_14031,.of59049_14031,by decide +kernel,.b59049_14031,b59049_14031[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b59049_29502,.of59049_29502,by decide +kernel,.b59049_29502,b59049_29502[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b59049_44039,.of59049_44039,by decide +kernel,.b59049_44039,b59049_44039[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b59049_49185,.of59049_49185,by decide +kernel,.b59049_49185,b59049_49185[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b59049_9819,.of59049_9819,by decide +kernel,.b59049_9819,b59049_9819[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b6561_191,.of6561_191,by decide +kernel,.b6561_191,b6561_191[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b6561_2747,.of6561_2747,by decide +kernel,.b6561_2747,b6561_2747[21]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b6561_3297,.of6561_3297,by decide +kernel,.b6561_3297,b6561_3297[16]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b6561_4664,.of6561_4664,by decide +kernel,.b6561_4664,b6561_4664[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b6561_4935,.of6561_4935,by decide +kernel,.b6561_4935,b6561_4935[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b6561_5217,.of6561_5217,by decide +kernel,.b6561_5217,b6561_5217[11]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b6561_5595,.of6561_5595,by decide +kernel,.b6561_5595,b6561_5595[11]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b6561_858,.of6561_858,by decide +kernel,.b6561_858,b6561_858[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b729_339,.of729_339,by decide +kernel,.b729_339,b729_339[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b729_437,.of729_437,by decide +kernel,.b729_437,b729_437[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b729_629,.of729_629,by decide +kernel,.b729_629,b729_629[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b729_629,.of729_629,by decide +kernel,.b729_629,b729_629[20]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b729_663,.of729_663,by decide +kernel,.b729_663,b729_663[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩
  · exact ⟨b729_96,.of729_96,by decide +kernel,.b729_96,b729_96[4]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),rfl,rfl⟩

theorem supply {b : ℕ} (wide : b%294912=93970) (hit : Request b) : Shield b := by
  obtain ⟨p,mem,u,eq,c⟩ := hit
  obtain ⟨gs,comp,ne,reg,g,mg,ac,sd⟩ := registered p mem
  have one : b%576=82 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 576 ∣ 294912),wide]
  have e : b=value g.form u := by simp only [value,ac,sd,eq]
  have old : Row314RebookedFootprints.Shield b := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨one,gs,comp,ne,g,mg,?_⟩
    rw [e]
    simp [value]
  exact .seed old (Or.inr ⟨_,c,⟨_,_,reg,g,mg,u,rfl,e⟩⟩)

def listed (f : Form) (gs : List Gate) : Bool :=
  gs.all fun g => decide (Avoids g.form.constant g.form.slope 294912 93970) ||
    decide ((g.form.constant,g.form.slope,f.constant,f.slope) ∈ menu)

theorem via_edge {a b : ℕ} (wide : b%294912=93970) (c : CheapSix a) (edge : Edge a b) :
    Request b := by
  obtain ⟨f,gs,reg,g,mg,t,rfl,rfl⟩ := edge
  have ok : listed f gs=true := by cases reg <;> decide +kernel
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok g mg) with off|hit
  · exact (avoids_at (of_decide_eq_true off) t wide).elim
  exact ⟨_,of_decide_eq_true hit,t,rfl,c⟩

theorem direct (t : ℕ) : Request (27023769890578+21134460321792*t) := by
  refine ⟨(165393231634,110075314176,45426610,30233088),by decide +kernel,244+192*t,?_,?_⟩
  · change _ = 165393231634 + 110075314176 * (244+192*t)
    ring
  · change CheapSix (45426610+30233088*(244+192*t))
    rw [show 45426610+30233088*(244+192*t) = 7422300082 + 5804752896*t by ring]
    refine Or.inr (Or.inr ?_)
    apply Row314TwoFamilyLower.SixImages.ray11
    omega

theorem image {b : ℕ} (wide : b%294912=93970) (hit : Row314RepriceLower.DirectImages b) :
    Request b := by
  cases hit with
  | ray0 t => exact (avoids_at (by decide +kernel : Avoids 169400530 143327232 294912 93970) t wide).elim
  | ray1 t => exact (avoids_at (by decide +kernel : Avoids 217176274 143327232 294912 93970) t wide).elim
  | ray2 t => exact (avoids_at (by decide +kernel : Avoids 301156498 254803968 294912 93970) t wide).elim
  | ray3 t => exact (avoids_at (by decide +kernel : Avoids 386091154 254803968 294912 93970) t wide).elim
  | ray4 t => exact (avoids_at (by decide +kernel : Avoids 5086988434 4831838208 294912 93970) t wide).elim
  | ray5 t => exact (avoids_at (by decide +kernel : Avoids 5144340754 2579890176 294912 93970) t wide).elim
  | ray6 t => exact (avoids_at (by decide +kernel : Avoids 23149533394 11609505792 294912 93970) t wide).elim
  | ray7 t => exact (avoids_at (by decide +kernel : Avoids 41154726034 20639121408 294912 93970) t wide).elim
  | ray8 t => exact (avoids_at (by decide +kernel : Avoids 94931992018 77309411328 294912 93970) t wide).elim
  | ray9 t => exact (avoids_at (by decide +kernel : Avoids 136744552594 77309411328 294912 93970) t wide).elim
  | ray10 t => exact (avoids_at (by decide +kernel : Avoids 154156157074 77309411328 294912 93970) t wide).elim
  | ray11 t => exact (avoids_at (by decide +kernel : Avoids 161728380370 154618822656 294912 93970) t wide).elim
  | ray12 t => exact (avoids_at (by decide +kernel : Avoids 173067324562 97844723712 294912 93970) t wide).elim
  | ray13 t => exact (avoids_at (by decide +kernel : Avoids 200822465746 173946175488 294912 93970) t wide).elim
  | ray14 t => exact (avoids_at (by decide +kernel : Avoids 280554874066 173946175488 294912 93970) t wide).elim
  | ray15 t => exact (avoids_at (by decide +kernel : Avoids 357017716882 309237645312 294912 93970) t wide).elim
  | ray16 t => exact (avoids_at (by decide +kernel : Avoids 498764220562 309237645312 294912 93970) t wide).elim
  | ray17 t => exact (avoids_at (by decide +kernel : Avoids 1112012375698 660451885056 294912 93970) t wide).elim
  | ray18 t => exact (avoids_at (by decide +kernel : Avoids 1387729143442 1174136684544 294912 93970) t wide).elim
  | ray19 t => exact (avoids_at (by decide +kernel : Avoids 1451960903314 1391569403904 294912 93970) t wide).elim
  | ray20 t => exact (avoids_at (by decide +kernel : Avoids 1471344879250 1391569403904 294912 93970) t wide).elim
  | ray21 t => exact (avoids_at (by decide +kernel : Avoids 1625963701906 1391569403904 294912 93970) t wide).elim
  | ray22 t => exact (avoids_at (by decide +kernel : Avoids 1761198548626 1391569403904 294912 93970) t wide).elim
  | ray23 t => exact (avoids_at (by decide +kernel : Avoids 1779108038290 1174136684544 294912 93970) t wide).elim
  | ray24 t => exact (avoids_at (by decide +kernel : Avoids 1779342873490 1391569403904 294912 93970) t wide).elim
  | ray25 t => exact (avoids_at (by decide +kernel : Avoids 2089820169874 1391569403904 294912 93970) t wide).elim
  | ray26 t => exact (avoids_at (by decide +kernel : Avoids 2225055016594 1391569403904 294912 93970) t wide).elim
  | ray27 t => exact (avoids_at (by decide +kernel : Avoids 2379673839250 1391569403904 294912 93970) t wide).elim
  | ray28 t => exact (avoids_at (by decide +kernel : Avoids 2399057815186 1391569403904 294912 93970) t wide).elim
  | ray29 t => exact (avoids_at (by decide +kernel : Avoids 5004055690642 2972033482752 294912 93970) t wide).elim
  | ray30 t => exact (avoids_at (by decide +kernel : Avoids 6005282197906 4696546738176 294912 93970) t wide).elim
  | ray31 t => exact (avoids_at (by decide +kernel : Avoids 6244781145490 5283615080448 294912 93970) t wide).elim
  | ray32 t => exact (avoids_at (by decide +kernel : Avoids 6728384849554 4174708211712 294912 93970) t wide).elim
  | ray33 t => exact (avoids_at (by decide +kernel : Avoids 7346860140178 4174708211712 294912 93970) t wide).elim
  | ray34 t => exact (avoids_at (by decide +kernel : Avoids 7482094986898 4174708211712 294912 93970) t wide).elim
  | ray35 t => exact (avoids_at (by decide +kernel : Avoids 8005986172306 5283615080448 294912 93970) t wide).elim
  | ray36 t => exact (avoids_at (by decide +kernel : Avoids 8100570277522 4174708211712 294912 93970) t wide).elim
  | ray37 t => exact (avoids_at (by decide +kernel : Avoids 8896099005586 5283615080448 294912 93970) t wide).elim
  | ray38 t => exact (avoids_at (by decide +kernel : Avoids 11101833147538 9393093476352 294912 93970) t wide).elim
  | ray39 t => exact (avoids_at (by decide +kernel : Avoids 14232864306322 9393093476352 294912 93970) t wide).elim
  | ray40 t => exact direct t
  | ray41 t => exact (avoids_at (by decide +kernel : Avoids 189640977565330 95105071448064 294912 93970) t wide).elim
  | ray42 t => exact (avoids_at (by decide +kernel : Avoids 853384399043986 427972821516288 294912 93970) t wide).elim
  | ray43 t => exact (avoids_at (by decide +kernel : Avoids 1517127820522642 760840571584512 294912 93970) t wide).elim

theorem shield_iff {b : ℕ} (wide : b%294912=93970) : Shield b ↔ Request b := by
  refine ⟨?_,supply wide⟩
  intro sh
  cases sh with
  | seed _ origin =>
    rcases origin with d|⟨a,c,e⟩
    · exact image wide d
    exact via_edge wide c e
  | next _ step =>
    have p := (HeavyLockShieldLinear.linear step).2.2
    rw [← Nat.mod_mod_of_dvd _ (by decide : 2304 ∣ 294912),wide] at p
    exact ((by decide : 93970 % 2304 ≠ 1234) p).elim

#print axioms registered
#print axioms supply
#print axioms via_edge
#print axioms direct
#print axioms image
#print axioms shield_iff
end CollatzConjecture.Row314NeighbourGates

/- Five gates meet this chart. Three have no cheap caller. A fourth admits
   exactly one subprogression, and the fifth is the usual gate 16. -/
namespace CollatzConjecture.Row314TernaryCallers
open Row314NeighbourGates (menu Request)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314TwoFamilyIndependentOne (SixDonor)
open Row314IndependentOwnOne (replace2187_1532)
open Row314TwoFamilyLower (SixImages)
open ThreeHeightSixGateCertificates (Avoids Gate)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open HeavyLockOwnerCover (apart apart_sound)

set_option maxRecDepth 70000
set_option maxHeartbeats 80000000

def absent : List (ℕ × ℕ) := [(282208690,2293235712),
    (33931419058,36691771392),
    (48446591410,165112971264)]
def steps : List (ℕ × ℕ) := [(0,1),
    (251,2048),
    (4806,16384),
    (12161,16384),
    (30301,32768)]

def Absent (x : ℕ) : Prop :=
  (∃ p ∈ absent, ∃ z, x=p.1+p.2*z) ∨
    (∃ z, x=367698770866+495338913792*z ∧ z%256≠141)
def clear (a d : ℕ) := absent.all (fun p => apart a d p.1 p.2) &&
  (apart a d 367698770866 495338913792 || decide (a=32867482546 ∧ d=19327352832))
def easy (gs : List Gate) := gs.all fun g => clear g.form.constant g.form.slope
def allClear (rs : List Row314FootOne.Ticket) :=
  rs.all fun r => clear r.gate.form.constant r.gate.form.slope

variable {x a d t : ℕ}

theorem disjoint (off : Absent x) (ok : clear a d=true) (k : ℕ) (eq : x=a+d*k) : False := by
  obtain ⟨every,single⟩ := Bool.and_eq_true_iff.mp ok
  have one : x % d = a % d := by rw [eq,Nat.add_mul_mod_self_left]
  rcases off with ⟨p,mem,z,hit⟩|⟨z,hit,bad⟩
  · have yes := List.all_eq_true.mp every p mem
    have two : x % p.2 = p.1 % p.2 := by rw [hit,Nat.add_mul_mod_self_left]
    rw [apart_sound one two] at yes
    contradiction
  rcases Bool.or_eq_true_iff.mp single with away|here
  · have two : x%495338913792=367698770866%495338913792 := by rw [hit,Nat.add_mul_mod_self_left]
    rw [apart_sound one two] at away
    contradiction
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true here
  have common : Nat.ModEq 19327352832 (367698770866+495338913792*z)
      (367698770866+495338913792*141) := by
    rw [← hit]
    exact one
  exact bad ((common.add_left_cancel' 367698770866).cancel_left_div_gcd (by decide))

theorem no_ticket (off : Absent x) (h : SixDonor x) : False := by
  obtain ⟨_,rs,tag,r,mem,k,eq⟩ := h
  have yes : allClear rs=true := by cases tag <;> decide +kernel
  exact disjoint off (List.all_eq_true.mp yes r mem) k eq

theorem no_gate (off : Absent x) (h : Row314CarrySix.Edge t x) : False := by
  obtain ⟨f,gs,tag,g,mem,k,_,eq⟩ := h
  have yes : easy gs=true := by cases tag <;> decide +kernel
  exact disjoint off (List.all_eq_true.mp yes g mem) k eq

theorem no_image (off : Absent x) (h : SixImages x) : False := by
  cases h with
  | ray0 t _ => exact disjoint (a:=123919282) (d:=63700992) off (by decide +kernel) t rfl
  | ray1 t _ => exact disjoint (a:=146867122) (d:=75497472) off (by decide +kernel) t rfl
  | ray2 t _ => exact disjoint (a:=363106738) (d:=339738624) off (by decide +kernel) t rfl
  | ray3 t _ => exact disjoint (a:=610846642) (d:=362797056) off (by decide +kernel) t rfl
  | ray4 t _ => exact disjoint (a:=1601921458) (d:=1207959552) off (by decide +kernel) t rfl
  | ray5 t _ => exact disjoint (a:=2316852658) (d:=1811939328) off (by decide +kernel) t rfl
  | ray6 t _ => exact disjoint (a:=3604323250) (d:=2717908992) off (by decide +kernel) t rfl
  | ray7 t _ => exact disjoint (a:=3672876466) (d:=2717908992) off (by decide +kernel) t rfl
  | ray8 t _ => exact disjoint (a:=4593941938) (d:=3623878656) off (by decide +kernel) t rfl
  | ray9 t _ => exact disjoint (a:=6107508658) (d:=3057647616) off (by decide +kernel) t rfl
  | ray10 t _ => exact disjoint (a:=6436764082) (d:=4831838208) off (by decide +kernel) t rfl
  | ray11 t _ => exact disjoint (a:=7422300082) (d:=5804752896) off (by decide +kernel) t rfl
  | ray12 t _ => exact disjoint (a:=10042519474) (d:=6879707136) off (by decide +kernel) t rfl
  | ray13 t _ => exact disjoint (a:=14119604146) (d:=9663676416) off (by decide +kernel) t rfl

theorem expensive (off : Absent x) : ¬CheapSix x := by
  rintro (d|⟨_,t,h⟩|i)
  · exact no_ticket off d
  · exact no_gate off h
  exact no_image off i

def admissible (a d c s : ℕ) : Prop :=
  (a=165393231634 ∧ d=110075314176 ∧ c=45426610 ∧ s=30233088) ∨
  (a=67013100990226 ∧ d=90275517038592 ∧ c=367698770866 ∧ s=495338913792) ∨
  (c,s) ∈ absent

instance (a d c s : ℕ) : Decidable (admissible a d c s) := by unfold admissible; infer_instance

def fit (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (Avoids p.1 p.2.1 18874368 16019218) || steps.any fun q =>
    decide (q.1 < q.2 ∧ q.2=18874368/Nat.gcd 18874368 p.2.1 ∧
      (p.1+p.2.1*q.1)%18874368=16019218 ∧
      admissible (p.1+p.2.1*q.1) (p.2.1*q.2) (p.2.2.1+p.2.2.2*q.1) (p.2.2.2*q.2))

theorem checked : menu.all fit = true := by decide +kernel

def Admitted (b : ℕ) := ∃ z : ℕ, b=165393231634+110075314176*z ∧
  CheapSix (45426610+30233088*z)

def Special (b : ℕ) := ∃ t : ℕ, b=12795861003431698+23110532361879552*t

theorem rebase {b : ℕ} (h : b%18874368=16019218) (src : Request b) : Admitted b ∨ Special b := by
  obtain ⟨p,mem,u,eq,c⟩ := src
  have test := List.all_eq_true.mp checked p mem
  rcases Bool.or_eq_true_iff.mp test with away|someFit
  · rw [eq] at h
    exact (avoids_at (of_decide_eq_true away) u h).elim
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp someFit
  obtain ⟨lt,per,start,mode⟩ := of_decide_eq_true yes
  have mc : Nat.ModEq 18874368 (p.1+p.2.1*u) (p.1+p.2.1*q.1) := by
    rw [eq] at h
    exact h.trans start.symm
  have r : u%q.2=q.1 := by
    rw [← Nat.mod_eq_of_lt lt,per]
    exact (mc.add_left_cancel' p.1).cancel_left_div_gcd (by decide)
  let z := u/q.2
  have rep : u=q.1+q.2*z := by simpa only [r,z] using (Nat.mod_add_div u q.2).symm
  have lift (x y : ℕ) : x+y*u = (x+y*q.1)+y*q.2*z := by
    calc
      _ = x+y*(q.1+q.2*z) := congrArg (fun w => x+y*w) rep
      _ = _ := by ring
  rw [lift] at c
  rcases mode with ⟨a,d,x,s⟩|⟨a,d,x,s⟩|off
  · rw [x,s] at c
    exact Or.inl ⟨z,by rw [eq,lift,a,d],c⟩
  · rw [x,s] at c
    have ok : z%256=141 := by
      by_contra ne
      exact expensive (Or.inr ⟨z,rfl,ne⟩) c
    have idz : z=141+256*(z/256) := by simpa only [ok] using (Nat.mod_add_div z 256).symm
    refine Or.inr ⟨z/256,?_⟩
    rw [eq,lift,a,d]
    exact (congrArg (fun w => 67013100990226+90275517038592*w) idz).trans (by ring)
  exact (expensive (Or.inl ⟨_,off,z,rfl⟩) c).elim

theorem special_paid {b : ℕ} (line : Special b) : Shield b := by
  obtain ⟨t,rfl⟩ := line
  have wide : (12795861003431698+23110532361879552*t)%294912=93970 := by
    omega
  apply Row314NeighbourGates.supply wide
  refine ⟨(6230707858,5509980288,34187698,30233088),by decide +kernel,2322305+4194304*t,?_,?_⟩
  · change _ = 6230707858+5509980288*(2322305+4194304*t)
    ring
  change CheapSix (34187698+30233088*(2322305+4194304*t))
  refine Or.inl ⟨by omega,replace2187_1532,.breplace2187_1532,
    replace2187_1532[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),3631+6561*t,?_⟩
  change _ = 32867482546+19327352832*(3631+6561*t)
  ring

theorem classify {b : ℕ} (h : b%18874368=16019218) : Shield b ↔ Admitted b ∨ Special b := by
  have wide : b%294912=93970 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 294912 ∣ 18874368),h]
  refine ⟨fun sh => rebase h ((Row314NeighbourGates.shield_iff wide).mp sh),?_⟩
  rintro (⟨u,rfl,c⟩|sp)
  · exact Row314NeighbourShield.from_request (u:=u) c
  exact special_paid sp

theorem restrict {b : ℕ} (h : b%150994944=53767954) (sh : Shield b) : Admitted b := by
  have large : b%18874368=16019218 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 18874368 ∣ 150994944),h]
  rcases (classify large).mp sh with hit|⟨t,rfl⟩
  · exact hit
  exact (avoids_at (by decide +kernel : Avoids 12795861003431698 23110532361879552
    150994944 53767954) t h).elim

theorem absent16 {b : ℕ} (h : b%37748736=34893586) : ¬ Shield b := by
  have large : b%18874368=16019218 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 18874368 ∣ 37748736),h]
  intro sh
  rcases (classify large).mp sh with ⟨u,rfl,_⟩|⟨t,rfl⟩
  · exact avoids_at (by decide +kernel : Avoids 165393231634 110075314176 37748736 34893586) u h
  exact avoids_at (by decide +kernel : Avoids 12795861003431698 23110532361879552 37748736 34893586) t h

theorem absent17 {b : ℕ} (h : b%75497472=16019218) : ¬ Shield b := by
  have large : b%18874368=16019218 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 18874368 ∣ 75497472),h]
  intro sh
  rcases (classify large).mp sh with ⟨u,rfl,_⟩|⟨t,rfl⟩
  · exact avoids_at (by decide +kernel : Avoids 165393231634 110075314176 75497472 16019218) u h
  exact avoids_at (by decide +kernel : Avoids 12795861003431698 23110532361879552 75497472 16019218) t h

theorem special18 {b : ℕ} (h : b%150994944=129265426) : Shield b ↔ Special b := by
  have large : b%18874368=16019218 := by
    rw [← Nat.mod_mod_of_dvd b (by decide : 18874368 ∣ 150994944),h]
  refine ⟨fun sh => ?_,special_paid⟩
  rcases (classify large).mp sh with ⟨u,rfl,_⟩|sp
  · exact (avoids_at (by decide +kernel : Avoids 165393231634 110075314176 150994944 129265426) u h).elim
  exact sp

#print axioms disjoint
#print axioms no_ticket
#print axioms no_gate
#print axioms no_image
#print axioms expensive
#print axioms checked
#print axioms rebase
#print axioms special_paid
#print axioms classify
#print axioms restrict
#print axioms absent16
#print axioms absent17
#print axioms special18
end CollatzConjecture.Row314TernaryCallers

/- Complete list of primitive occurrences on the broad binary class, and
   all possible terminal parameters that a dependency can supply there.
   A distinct owner must pass an actual reference test. -/
namespace CollatzConjecture.Row314NeighbourGraph
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Edge Claim)
open Row314CheckedSegments (Segment ofList append)
open Row314CompFiveData
open Row314CompFiveGraph
open RayFortyClass1841 (Mark cost)
open Row314TwoFamilyIndependentFootprints (Shield)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open ThreeHeightSixGateCertificates (Avoids value)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 8192

def Broad (b : ℕ) : Prop := b%294912=93970

def entries : List (ℕ × ℕ × ℕ) :=
  [(102,264601038610,927712935936),
   (107,883076329234,927712935936),
   (143,4262383378,4353564672),
   (252,74462424850,77309411328),
   (440,110740434706,154618822656),
   (523,88937295634,1236950581248),
   (592,998797143826,1391569403904),
   (602,27974266642,86973087744),
   (618,441817788178,463856467968),
   (734,63155793682,347892350976),
   (837,70127117074,132239526912),
   (863,117623680786,695784701952),
   (879,17152765714,19327352832),
   (900,10100240146,28991029248),
   (932,112547950354,347892350976),
   (1050,268721938,1088391168),
   (1495,732802834,967458816),
   (1818,86478909202,1236950581248),
   (1832,1472611020562,1855425871872),
   (2006,3111415570,9663676416),
   (2073,12479590162,19327352832),
   (2143,189174935314,391378894848),
   (2301,2039377620754,2087354105856),
   (2302,647808216850,2087354105856),
   (2526,305365544722,743008370688),
   (2551,3858741063442,6262062317568),
   (2552,19669249810,173946175488),
   (2643,360633233170,1565515579392),
   (2737,190562201362,927712935936),
   (2784,101543698,191102976),
   (3094,420400688914,927712935936),
   (3207,20797714,136048896),
   (3230,1658475474706,2348273369088),
   (3259,85935681298,154618822656),
   (3392,573107986,77309411328),
   (3441,85835411218,347892350976),
   (3456,192992571154,618475290624),
   (3501,874613534482,1391569403904),
   (3629,55789358968594,507227047723008),
   (3820,23750536978,130459631616),
   (3838,12320927506,38654705664),
   (3881,106642337554,695784701952),
   (3885,422490435346,927712935936),
   (3905,5597228818,19327352832),
   (4041,325902856978,892616806656),
   (4244,304148242,322486272),
   (4319,163475218,214990848),
   (4575,9181027090,99179645184),
   (4595,921441431314,1043677052928),
   (4643,1150953746194,6262062317568),
   (4683,103334899474,705277476864),
   (4823,116306013970,173946175488)]

def incoming (j : ℕ) : List (ℕ × ℕ) :=
  if j=102 then [(156,1152),
    (540,4608),
    (732,1152),
    (3996,4608),
    (48060,393216),
    (104078,524288),
    (107572,131072),
    (108860,524288),
    (181678,524288),
    (317548,1179648),
    (631860,2359296),
    (895292,1048576),
    (1158132,301989888),
    (1419580,3145728),
    (1563420,23887872),
    (1685568,1769472),
    (1790452,12582912),
    (1823732,4194304),
    (2068910,4194304),
    (2448008,4194304),
    (2828468,4194304),
    (3491396,8388608),
    (3770868,134217728),
    (5068708,16777216),
    (5125506,113246208),
    (5224512,5308416),
    (5634992,67108864),
    (6550342,8388608),
    (7205876,8388608),
    (7357588,16777216),
    (7400248,33554432),
    (7834612,8388608),
    (10311588,50331648),
    (10892674,169869312),
    (16603044,16777216),
    (17016774,100663296),
    (17935348,50331648),
    (19733492,134217728),
    (20129878,25165824),
    (22626220,25165824),
    (26448684,301989888),
    (27965748,67108864),
    (29012564,33554432),
    (29666306,67108864),
    (29767042,56623104),
    (30694780,679477248),
    (32566072,134217728),
    (33817004,67108864),
    (35477412,50331648),
    (39955444,50331648),
    (44899316,67108864),
    (48641410,169869312),
    (49312764,67108864),
    (49691748,268435456),
    (60983796,268435456),
    (61980180,100663296),
    (64143784,201326592),
    (66120504,67108864),
    (67107838,201326592),
    (67515778,169869312),
    (72234370,113246208),
    (73021876,268435456),
    (73183794,100663296),
    (73509876,150994944),
    (79706852,536870912),
    (80636404,452984832),
    (82947060,100663296),
    (84125638,100663296),
    (87803012,134217728),
    (89730036,268435456),
    (92625396,100663296),
    (93557548,301989888),
    (99674936,268435456),
    (101821428,301989888),
    (104434164,134217728),
    (105264514,169869312),
    (107103828,536870912),
    (108376426,150994944),
    (109722612,268435456),
    (124138882,169869312),
    (127111980,301989888),
    (128785396,134217728),
    (130329602,134217728),
    (138289156,268435456),
    (161887618,169869312),
    (166606210,1528823808),
    (172051228,201326592),
    (194220844,301989888),
    (198361512,201326592),
    (208776180,905969664),
    (227775276,905969664),
    (230477244,1207959552),
    (233892664,268435456),
    (245690804,536870912),
    (294884140,905969664),
    (303324540,339738624),
    (336475522,1528823808),
    (373606302,536870912),
    (416316586,905969664),
    (432957940,452984832),
    (483679612,679477248),
    (506344834,1528823808),
    (529765164,905969664),
    (596874028,905969664),
    (617720820,905969664),
    (676214146,1528823808),
    (823891330,2415919104),
    (831630324,905969664),
    (831755052,905969664),
    (846083458,1528823808),
    (898863916,905969664),
    (1015952770,1528823808),
    (1185822082,4586471424),
    (1355691394,1528823808),
    (1525560706,1528823808),
    (2714645890,4586471424),
    (2857278252,5435817984),
    (4243469698,4586471424)] else
  if j=107 then [(2198,4096),
    (213034,4194304),
    (339538,1492992),
    (401178,16777216),
    (545766,1048576),
    (807910,1048576),
    (1049906,4194304),
    (1809950,2097152),
    (2539030,63700992),
    (4440658,17915904),
    (6642942,33554432),
    (7296684,67108864),
    (7472150,8388608),
    (8012806,8388608),
    (11447382,67108864),
    (26943142,67108864),
    (28410284,67108864),
    (40851116,134217728),
    (250109606,536870912)] else
  if j=143 then [(48330,262144),
    (1449686,4194304),
    (122185954,1207959552)] else
  if j=252 then [(219456,294912),
    (225859583,3439853568)] else
  if j=592 then [(1762208,3145728)] else
  if j=602 then [(1546591,8388608),
    (26924864,100663296),
    (94033728,100663296)] else
  if j=618 then [(1846841,2097152)] else
  if j=837 then [(1404,4096),
    (395008,524288)] else
  if j=879 then [(22697222,33554432)] else
  if j=900 then [(1896334070,2038431744)] else
  if j=932 then [(86679,393216),
    (217751,393216),
    (241451,2097152),
    (348823,393216)] else
  if j=1818 then [(262573,524288),
    (33153172,33554432)] else
  if j=1832 then [(391232,1048576),
    (20260831,67108864)] else
  if j=2006 then [(181,1024),
    (437,2048),
    (78383,131072),
    (498299,4194304),
    (2266816,8388608),
    (6461120,8388608),
    (26803232,169869312),
    (74247796,301989888)] else
  if j=2073 then [(2010,524288),
    (2730,4096),
    (6741,98304),
    (12412,118098),
    (12867,294912),
    (100117,884736),
    (157618,196608),
    (270677,1048576),
    (375319,12582912),
    (461400,25165824),
    (731809,1179648),
    (912504,2097152),
    (926037,1048576),
    (1148890,14155776),
    (1358684,4194304),
    (1443802,1572864),
    (2721754,14155776),
    (3198883,8388608),
    (4294618,14155776),
    (6666775,12582912),
    (7393187,8388608),
    (7440346,14155776),
    (8763927,12582912),
    (9013210,14155776),
    (12158938,14155776),
    (26041408,452984832),
    (27157845,50331648),
    (53000758,67108864),
    (66849443,67108864),
    (73994266,268435456),
    (126704704,150994944),
    (177036352,452984832),
    (223488061,268435456),
    (578440020,48922361856),
    (946003619,1073741824)] else
  if j=2552 then [(786,65536),
    (2137953,4194304),
    (4090545,12582912)] else
  if j=2643 then [(1407786,3145728),
    (2343082,4194304),
    (21092151,25165824),
    (49899620,67108864)] else
  if j=3207 then [(1224,4608)] else
  if j=3230 then [(283618,331776),
    (429988,11943936)] else
  if j=3392 then [(132427,221184),
    (219629152,859963392),
    (792938080,859963392)] else
  if j=3441 then [(11344516,67108864)] else
  if j=3456 then [(119058,393216),
    (152157,196608),
    (168210,393216),
    (176268,221184),
    (186366,221184),
    (16800753,169869312),
    (32153370,214990848),
    (35675121,169869312),
    (48258033,169869312),
    (54549489,169869312),
    (73423857,169869312),
    (92298225,169869312),
    (104881137,169869312),
    (111172593,169869312),
    (130046961,169869312),
    (148921329,169869312),
    (161504241,169869312),
    (167795697,169869312)] else
  if j=3820 then [(7343963,16777216),
    (62678929,113246208),
    (392845729,2717908992),
    (4624411685,5435817984)] else
  if j=3881 then [(2308710,2359296)] else
  if j=3885 then [(12344,17496)] else
  []

private def watched (j : ℕ) : Prop := (0x800000000000000000000000000000000008000000000800000000000800008000000000000000000000000000000000000000000000000000000000000000800000000000000000100000000000000000000000000000000000000000000000000200000000000000000000000000000000020000220000000000400010000000000000000000000000000000000000000000000020000000000000000000000000000000200000000001000200000000000100000000000000000000000000000000080000004000008000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000001000000000002000000000000000000000008000000000000000000000180000040000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000080000000000000000200000000000000004000000000000000000000000000000000000000000100040000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000100000001000008000800000200000000000000000000000004000000000000000000000000000040004010000000000000000080000000000000000000100000000000000000000000000000000000000000000001000000000000000000000000000800000000840000000000000000000000000 >>> j) % 2 = 1
private instance (j : ℕ) : Decidable (watched j) := by unfold watched; infer_instance

private theorem watching {j a d : ℕ} (h : (j,a,d) ∈ entries) : watched j := by
  have all : entries.all (fun t => decide (watched t.1))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all (j,a,d) h)

def Supplied (j v : ℕ) : Prop := ∃ x ∈ incoming j, ∃ u, v=x.1+x.2*u

def Located (i z b : ℕ) : Prop :=
  ∃ j a d v, (j,a,d) ∈ entries ∧ b=a+d*v ∧ ((i=j ∧ z=v) ∨ Supplied j v)

private def edgeCheck (i : ℕ) (e : Edge) : Bool :=
  match e.prior with
  | some _ => true
  | none => decide (Avoids e.gate.form.constant e.gate.form.slope 294912 93970) ||
    decide ((i,e.gate.form.constant,e.gate.form.slope) ∈ entries)

private def reference (n : Node) (j : ℕ) (e : Edge) : Bool :=
  match e.prior with
  | none => true
  | some k =>
    match (n.claims header)[k]?, header j with
    | some d, some g => decide (d.form.constant≠g.form.constant ∨ d.form.slope≠g.form.slope ∨
        (offset d.form e.gate.form,stride d.form e.gate.form) ∈ incoming j)
    | _,_ => true

private def nodeCheck (i : ℕ) (n : Node) : Bool :=
  n.edges.all (edgeCheck i) && n.deps.all (fun j => decide (¬watched j) || n.edges.all (reference n j))

-- Segment assembly from Row314DetachedAudit, with reference tests at the target header.
private def chunk : ℕ → List Node → Bool
  | _, [] => true
  | start, n::ns => nodeCheck start n && chunk (start+1) ns

private def Checks {start count : ℕ} (segment : Segment header start count) : Prop :=
  ∀ k n, segment.get k = some n → nodeCheck (start+k) n = true

private theorem get_checked {start : ℕ} {ns : List Node} (ok : chunk start ns = true)
    {k : ℕ} {n : Node} (hit : ns[k]? = some n) : nodeCheck (start+k) n=true := by
  induction ns generalizing start k with
  | nil => simp at hit
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have eq : a=n := Option.some.inj hit
      simpa only [Nat.add_zero,eq] using head
    | succ k =>
      have next := ih tail (show rest[k]?=some n from hit)
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using next

private theorem ofList_checks {start : ℕ} {ns : List Node}
    {ok : Row314EnvelopeFootprintBatch.check header start ns=true}
    (audit : chunk start ns=true) : Checks (ofList ok) := by
  intro k n hit
  exact get_checked audit (show ns[k]?=some n from hit)

private theorem append_checks {start a b : ℕ}
    {left : Segment header start a} {right : Segment header (start+a) b}
    (lo : Checks left) (hi : Checks right) : Checks (append left right) := by
  intro k n hit
  change (if k<a then left.get k else right.get (k-a))=some n at hit
  split at hit
  · exact lo _ _ hit
  · have eq : start+a+(k-a)=start+k := by omega
    exact eq ▸ hi _ _ hit

-- BEGIN checked graph segments
private theorem part0_audit : Checks part0 := by
  change Checks ((append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part1_audit : Checks part1 := by
  change Checks ((append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part2_audit : Checks part2 := by
  change Checks ((append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part3_audit : Checks part3 := by
  change Checks ((append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part4_audit : Checks part4 := by
  change Checks ((append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part5_audit : Checks part5 := by
  change Checks ((append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part6_audit : Checks part6 := by
  change Checks ((append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part7_audit : Checks part7 := by
  change Checks ((append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part8_audit : Checks part8 := by
  change Checks ((append (append (append (append (ofList valid192) (append (ofList valid193) (ofList valid194))) (append (ofList valid195) (append (ofList valid196) (ofList valid197)))) (append (append (ofList valid198) (append (ofList valid199) (ofList valid200))) (append (ofList valid201) (append (ofList valid202) (ofList valid203))))) (append (append (append (ofList valid204) (append (ofList valid205) (ofList valid206))) (append (ofList valid207) (append (ofList valid208) (ofList valid209)))) (append (append (ofList valid210) (append (ofList valid211) (ofList valid212))) (append (ofList valid213) (append (ofList valid214) (ofList valid215)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part9_audit : Checks part9 := by
  change Checks ((append (append (append (append (ofList valid216) (append (ofList valid217) (ofList valid218))) (append (ofList valid219) (append (ofList valid220) (ofList valid221)))) (append (append (ofList valid222) (append (ofList valid223) (ofList valid224))) (append (ofList valid225) (append (ofList valid226) (ofList valid227))))) (append (append (append (ofList valid228) (append (ofList valid229) (ofList valid230))) (append (ofList valid231) (append (ofList valid232) (ofList valid233)))) (append (append (ofList valid234) (append (ofList valid235) (ofList valid236))) (append (ofList valid237) (append (ofList valid238) (ofList valid239)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part10_audit : Checks part10 := by
  change Checks ((append (append (append (append (ofList valid240) (append (ofList valid241) (ofList valid242))) (append (ofList valid243) (append (ofList valid244) (ofList valid245)))) (append (append (ofList valid246) (append (ofList valid247) (ofList valid248))) (append (ofList valid249) (append (ofList valid250) (ofList valid251))))) (append (append (append (ofList valid252) (append (ofList valid253) (ofList valid254))) (append (ofList valid255) (append (ofList valid256) (ofList valid257)))) (append (append (ofList valid258) (append (ofList valid259) (ofList valid260))) (append (ofList valid261) (append (ofList valid262) (ofList valid263)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part11_audit : Checks part11 := by
  change Checks ((append (append (append (append (ofList valid264) (append (ofList valid265) (ofList valid266))) (append (ofList valid267) (append (ofList valid268) (ofList valid269)))) (append (append (ofList valid270) (append (ofList valid271) (ofList valid272))) (append (ofList valid273) (append (ofList valid274) (ofList valid275))))) (append (append (append (ofList valid276) (append (ofList valid277) (ofList valid278))) (append (ofList valid279) (append (ofList valid280) (ofList valid281)))) (append (append (ofList valid282) (append (ofList valid283) (ofList valid284))) (append (ofList valid285) (append (ofList valid286) (ofList valid287)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part12_audit : Checks part12 := by
  change Checks ((append (append (append (append (ofList valid288) (append (ofList valid289) (ofList valid290))) (append (ofList valid291) (append (ofList valid292) (ofList valid293)))) (append (append (ofList valid294) (append (ofList valid295) (ofList valid296))) (append (ofList valid297) (append (ofList valid298) (ofList valid299))))) (append (append (append (ofList valid300) (append (ofList valid301) (ofList valid302))) (append (ofList valid303) (append (ofList valid304) (ofList valid305)))) (append (append (ofList valid306) (append (ofList valid307) (ofList valid308))) (append (ofList valid309) (append (ofList valid310) (ofList valid311)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part13_audit : Checks part13 := by
  change Checks ((append (append (append (append (ofList valid312) (append (ofList valid313) (ofList valid314))) (append (ofList valid315) (append (ofList valid316) (ofList valid317)))) (append (append (ofList valid318) (append (ofList valid319) (ofList valid320))) (append (ofList valid321) (append (ofList valid322) (ofList valid323))))) (append (append (append (ofList valid324) (append (ofList valid325) (ofList valid326))) (append (ofList valid327) (append (ofList valid328) (ofList valid329)))) (append (append (ofList valid330) (append (ofList valid331) (ofList valid332))) (append (ofList valid333) (append (ofList valid334) (ofList valid335)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part14_audit : Checks part14 := by
  change Checks ((append (append (append (append (ofList valid336) (append (ofList valid337) (ofList valid338))) (append (ofList valid339) (append (ofList valid340) (ofList valid341)))) (append (append (ofList valid342) (append (ofList valid343) (ofList valid344))) (append (ofList valid345) (append (ofList valid346) (ofList valid347))))) (append (append (append (ofList valid348) (append (ofList valid349) (ofList valid350))) (append (ofList valid351) (append (ofList valid352) (ofList valid353)))) (append (append (ofList valid354) (append (ofList valid355) (ofList valid356))) (append (ofList valid357) (append (ofList valid358) (ofList valid359)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part15_audit : Checks part15 := by
  change Checks ((append (append (append (append (ofList valid360) (append (ofList valid361) (ofList valid362))) (append (ofList valid363) (append (ofList valid364) (ofList valid365)))) (append (append (ofList valid366) (append (ofList valid367) (ofList valid368))) (append (ofList valid369) (append (ofList valid370) (ofList valid371))))) (append (append (append (ofList valid372) (append (ofList valid373) (ofList valid374))) (append (ofList valid375) (append (ofList valid376) (ofList valid377)))) (append (append (ofList valid378) (append (ofList valid379) (ofList valid380))) (append (ofList valid381) (append (ofList valid382) (ofList valid383)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part16_audit : Checks part16 := by
  change Checks ((append (append (append (append (ofList valid384) (append (ofList valid385) (ofList valid386))) (append (ofList valid387) (append (ofList valid388) (ofList valid389)))) (append (append (ofList valid390) (append (ofList valid391) (ofList valid392))) (append (ofList valid393) (append (ofList valid394) (ofList valid395))))) (append (append (append (ofList valid396) (append (ofList valid397) (ofList valid398))) (append (ofList valid399) (append (ofList valid400) (ofList valid401)))) (append (append (ofList valid402) (append (ofList valid403) (ofList valid404))) (append (ofList valid405) (append (ofList valid406) (ofList valid407)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part17_audit : Checks part17 := by
  change Checks ((append (append (append (append (ofList valid408) (append (ofList valid409) (ofList valid410))) (append (ofList valid411) (append (ofList valid412) (ofList valid413)))) (append (append (ofList valid414) (append (ofList valid415) (ofList valid416))) (append (ofList valid417) (append (ofList valid418) (ofList valid419))))) (append (append (append (ofList valid420) (append (ofList valid421) (ofList valid422))) (append (ofList valid423) (append (ofList valid424) (ofList valid425)))) (append (append (ofList valid426) (append (ofList valid427) (ofList valid428))) (append (ofList valid429) (append (ofList valid430) (ofList valid431)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part18_audit : Checks part18 := by
  change Checks ((append (append (append (append (ofList valid432) (append (ofList valid433) (ofList valid434))) (append (ofList valid435) (append (ofList valid436) (ofList valid437)))) (append (append (ofList valid438) (append (ofList valid439) (ofList valid440))) (append (ofList valid441) (append (ofList valid442) (ofList valid443))))) (append (append (append (ofList valid444) (append (ofList valid445) (ofList valid446))) (append (ofList valid447) (append (ofList valid448) (ofList valid449)))) (append (append (ofList valid450) (append (ofList valid451) (ofList valid452))) (append (ofList valid453) (append (ofList valid454) (ofList valid455)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part19_audit : Checks part19 := by
  change Checks ((append (append (append (append (ofList valid456) (append (ofList valid457) (ofList valid458))) (append (ofList valid459) (append (ofList valid460) (ofList valid461)))) (append (append (ofList valid462) (append (ofList valid463) (ofList valid464))) (append (ofList valid465) (append (ofList valid466) (ofList valid467))))) (append (append (append (ofList valid468) (append (ofList valid469) (ofList valid470))) (append (ofList valid471) (append (ofList valid472) (ofList valid473)))) (append (append (ofList valid474) (append (ofList valid475) (ofList valid476))) (append (ofList valid477) (append (ofList valid478) (ofList valid479)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part20_audit : Checks part20 := by
  change Checks ((append (append (append (append (ofList valid480) (append (ofList valid481) (ofList valid482))) (append (ofList valid483) (append (ofList valid484) (ofList valid485)))) (append (append (ofList valid486) (append (ofList valid487) (ofList valid488))) (append (ofList valid489) (append (ofList valid490) (ofList valid491))))) (append (append (append (ofList valid492) (append (ofList valid493) (ofList valid494))) (append (ofList valid495) (append (ofList valid496) (ofList valid497)))) (append (append (ofList valid498) (append (ofList valid499) (ofList valid500))) (append (ofList valid501) (append (ofList valid502) (ofList valid503)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part21_audit : Checks part21 := by
  change Checks ((append (append (append (append (ofList valid504) (append (ofList valid505) (ofList valid506))) (append (ofList valid507) (append (ofList valid508) (ofList valid509)))) (append (append (ofList valid510) (append (ofList valid511) (ofList valid512))) (append (ofList valid513) (append (ofList valid514) (ofList valid515))))) (append (append (append (ofList valid516) (append (ofList valid517) (ofList valid518))) (append (ofList valid519) (append (ofList valid520) (ofList valid521)))) (append (append (ofList valid522) (append (ofList valid523) (ofList valid524))) (append (ofList valid525) (append (ofList valid526) (ofList valid527)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part22_audit : Checks part22 := by
  change Checks ((append (append (append (append (ofList valid528) (append (ofList valid529) (ofList valid530))) (append (ofList valid531) (append (ofList valid532) (ofList valid533)))) (append (append (ofList valid534) (append (ofList valid535) (ofList valid536))) (append (ofList valid537) (append (ofList valid538) (ofList valid539))))) (append (append (append (ofList valid540) (append (ofList valid541) (ofList valid542))) (append (ofList valid543) (append (ofList valid544) (ofList valid545)))) (append (append (ofList valid546) (append (ofList valid547) (ofList valid548))) (append (ofList valid549) (append (ofList valid550) (ofList valid551)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part23_audit : Checks part23 := by
  change Checks ((append (append (append (append (ofList valid552) (append (ofList valid553) (ofList valid554))) (append (ofList valid555) (append (ofList valid556) (ofList valid557)))) (append (append (ofList valid558) (append (ofList valid559) (ofList valid560))) (append (ofList valid561) (append (ofList valid562) (ofList valid563))))) (append (append (append (ofList valid564) (append (ofList valid565) (ofList valid566))) (append (ofList valid567) (append (ofList valid568) (ofList valid569)))) (append (append (ofList valid570) (append (ofList valid571) (ofList valid572))) (append (ofList valid573) (append (ofList valid574) (ofList valid575)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part24_audit : Checks part24 := by
  change Checks ((append (append (append (append (ofList valid576) (append (ofList valid577) (ofList valid578))) (append (ofList valid579) (append (ofList valid580) (ofList valid581)))) (append (append (ofList valid582) (append (ofList valid583) (ofList valid584))) (append (ofList valid585) (append (ofList valid586) (ofList valid587))))) (append (append (append (ofList valid588) (append (ofList valid589) (ofList valid590))) (append (ofList valid591) (append (ofList valid592) (ofList valid593)))) (append (append (ofList valid594) (append (ofList valid595) (ofList valid596))) (append (ofList valid597) (append (ofList valid598) (ofList valid599)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem part25_audit : Checks part25 := by
  change Checks ((append (append (append (append (ofList valid600) (ofList valid601)) (append (ofList valid602) (append (ofList valid603) (ofList valid604)))) (append (append (ofList valid605) (ofList valid606)) (append (ofList valid607) (append (ofList valid608) (ofList valid609))))) (append (append (append (ofList valid610) (ofList valid611)) (append (ofList valid612) (append (ofList valid613) (ofList valid614)))) (append (append (ofList valid615) (append (ofList valid616) (ofList valid617))) (append (ofList valid618) (append (ofList valid619) (ofList valid620)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

private theorem audit : ∀ i n, book.get i=some n → nodeCheck i n=true := by
  have assembled : Checks book :=
    (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))
  change ∀ i n, book.get i=some n → nodeCheck (0+i) n=true at assembled
  simpa only [Nat.zero_add] using assembled

private theorem supplied {i k j a s : ℕ} {n : Node} {e : Edge} {d : Claim}
    (found : book.get i=some n) (mem : e ∈ n.edges) (ref : e.prior=some k)
    (dep : (n.claims header)[k]?=some d) (member : j ∈ n.deps) (hdr : header j=some d)
    (rowHit : (j,a,s) ∈ entries) (z : ℕ) :
    Supplied j (offset d.form e.gate.form + stride d.form e.gate.form*z) := by
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (audit i n found)).2 j member
  rcases Bool.or_eq_true_iff.mp yes with off|checked
  · exact (of_decide_eq_true off (watching rowHit)).elim
  have hit := List.all_eq_true.mp checked e mem
  simp only [reference,ref,dep,hdr] at hit
  rcases of_decide_eq_true hit with bad|bad|ok
  · exact (bad rfl).elim
  · exact (bad rfl).elim
  exact ⟨_,ok,z,rfl⟩

theorem locate {i z b : ℕ} (used : Used i z b) (h : Broad b) : Located i z b := by
  revert h
  induction used with
  | @primitive i z n e found mem bare =>
    intro chart
    have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (audit _ _ found)).1 _ mem
    simp only [edgeCheck,bare] at good
    rcases Bool.or_eq_true_iff.mp good with off|hit
    · exact (avoids_at (of_decide_eq_true off) z chart).elim
    exact ⟨i,_,_,z,of_decide_eq_true hit,rfl,Or.inl ⟨rfl,rfl⟩⟩
  | @via i z n e k d j b found mem ref dep member hdr _ ih =>
    intro chart
    obtain ⟨l,a,s,v,hit,eq,actual⟩ := ih chart
    refine ⟨l,a,s,v,hit,eq,Or.inr ?_⟩
    rcases actual with ⟨id,addr⟩|prev
    · subst l
      rw [← addr]
      exact supplied found mem ref dep member hdr hit z
    exact prev

theorem restrict {extra : ℕ → Prop} {b : ℕ} (mark : Mark extra b) (h : Broad b) :
    ∃ j a d v, (j,a,d) ∈ entries ∧ b=a+d*v := by
  obtain ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩ := mark
  obtain ⟨j,a,d,v,hit,eq,_⟩ := locate used h
  exact ⟨j,a,d,v,hit,eq⟩

/-- A full chart containing the k18 gate-12 line. No terminal can reach it. -/
theorem clear18 (extra : ℕ → Prop) {b : ℕ} (phase : b%679477248=506752786) :
    ¬Mark extra b := by
  intro mark
  have wide : Broad b := by
    unfold Broad
    rw [← Nat.mod_mod_of_dvd b (by decide : 294912 ∣ 679477248),phase]
  obtain ⟨j,a,d,v,mem,rfl⟩ := restrict mark wide
  have all : entries.all (fun p => decide (Avoids p.2.1 p.2.2 679477248 506752786))=true :=
    by decide +kernel
  exact avoids_at (of_decide_eq_true (List.all_eq_true.mp all (j,a,d) mem)) v phase

theorem price18 (extra : ℕ → Prop) {b : ℕ} (phase : b%679477248=506752786)
    (sh : Shield b) : cost extra b = Row314CostedPointed.K*(2^30*b) := by
  classical
  have sc := shield_stock (x:=b) (by omega) sh
  exact (Row314CostlyTerminalLift.at_retained (clear18 extra phase)).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

#print axioms watching
#print axioms supplied
#print axioms locate
#print axioms restrict
#print axioms clear18
#print axioms price18

open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Price of the entire surviving k = 18 Shield, including its first buyer. -/
theorem actual18 (t : ℕ) :
    Row314PrepaidFrontier.old (12795861003431698+23110532361879552*t) =
      Row314CostedPointed.K*(2^30*(12795861003431698+23110532361879552*t)) := by
  have sh := Row314TernaryCallers.special_paid
    (b:=12795861003431698+23110532361879552*t) ⟨t,rfl⟩
  exact price18 Extra (by omega) sh

#print axioms actual18
end CollatzConjecture.Row314NeighbourGraph
