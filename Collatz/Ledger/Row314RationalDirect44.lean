import Collatz.Ledger.Row314BatchRationalAllCallers
import Collatz.Ledger.Row314RationalPositiveCycles

namespace CollatzConjecture.Row314RationalDirect44

open Function
open Row314BatchRationalReturns (Returns arm)
open Row314BatchRationalDiscount (cap)
open Row314BatchShieldCrossed (cost)
open Row314CommonRank (Paid parent)
open Row314RepriceLower (DirectImages)
open private count_append from Collatz.Ledger.Row314RationalLoopPowers

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 6000

/-- The physical constant and stride in the constructor order of DirectImages. -/
def root : Fin 44 → ℕ × ℕ := ![
  (169400530,143327232),
  (217176274,143327232),
  (301156498,254803968),
  (386091154,254803968),
  (5086988434,4831838208),
  (5144340754,2579890176),
  (23149533394,11609505792),
  (41154726034,20639121408),
  (94931992018,77309411328),
  (136744552594,77309411328),
  (154156157074,77309411328),
  (161728380370,154618822656),
  (173067324562,97844723712),
  (200822465746,173946175488),
  (280554874066,173946175488),
  (357017716882,309237645312),
  (498764220562,309237645312),
  (1112012375698,660451885056),
  (1387729143442,1174136684544),
  (1451960903314,1391569403904),
  (1471344879250,1391569403904),
  (1625963701906,1391569403904),
  (1761198548626,1391569403904),
  (1779108038290,1174136684544),
  (1779342873490,1391569403904),
  (2089820169874,1391569403904),
  (2225055016594,1391569403904),
  (2379673839250,1391569403904),
  (2399057815186,1391569403904),
  (5004055690642,2972033482752),
  (6005282197906,4696546738176),
  (6244781145490,5283615080448),
  (6728384849554,4174708211712),
  (7346860140178,4174708211712),
  (7482094986898,4174708211712),
  (8005986172306,5283615080448),
  (8100570277522,4174708211712),
  (8896099005586,5283615080448),
  (11101833147538,9393093476352),
  (14232864306322,9393093476352),
  (27023769890578,21134460321792),
  (189640977565330,95105071448064),
  (853384399043986,427972821516288),
  (1517127820522642,760840571584512)]

theorem on_root (i : Fin 44) (t : ℕ) : DirectImages ((root i).1+(root i).2*t) := by
  fin_cases i
  · exact .ray0 t
  · exact .ray1 t
  · exact .ray2 t
  · exact .ray3 t
  · exact .ray4 t
  · exact .ray5 t
  · exact .ray6 t
  · exact .ray7 t
  · exact .ray8 t
  · exact .ray9 t
  · exact .ray10 t
  · exact .ray11 t
  · exact .ray12 t
  · exact .ray13 t
  · exact .ray14 t
  · exact .ray15 t
  · exact .ray16 t
  · exact .ray17 t
  · exact .ray18 t
  · exact .ray19 t
  · exact .ray20 t
  · exact .ray21 t
  · exact .ray22 t
  · exact .ray23 t
  · exact .ray24 t
  · exact .ray25 t
  · exact .ray26 t
  · exact .ray27 t
  · exact .ray28 t
  · exact .ray29 t
  · exact .ray30 t
  · exact .ray31 t
  · exact .ray32 t
  · exact .ray33 t
  · exact .ray34 t
  · exact .ray35 t
  · exact .ray36 t
  · exact .ray37 t
  · exact .ray38 t
  · exact .ray39 t
  · exact .ray40 t
  · exact .ray41 t
  · exact .ray42 t
  · exact .ray43 t

theorem all_roots {b : ℕ} (hit : DirectImages b) :
    ∃ i : Fin 44, ∃ t, b=(root i).1+(root i).2*t := by
  cases hit with
  | ray0 t => exact ⟨0,t,rfl⟩
  | ray1 t => exact ⟨1,t,rfl⟩
  | ray2 t => exact ⟨2,t,rfl⟩
  | ray3 t => exact ⟨3,t,rfl⟩
  | ray4 t => exact ⟨4,t,rfl⟩
  | ray5 t => exact ⟨5,t,rfl⟩
  | ray6 t => exact ⟨6,t,rfl⟩
  | ray7 t => exact ⟨7,t,rfl⟩
  | ray8 t => exact ⟨8,t,rfl⟩
  | ray9 t => exact ⟨9,t,rfl⟩
  | ray10 t => exact ⟨10,t,rfl⟩
  | ray11 t => exact ⟨11,t,rfl⟩
  | ray12 t => exact ⟨12,t,rfl⟩
  | ray13 t => exact ⟨13,t,rfl⟩
  | ray14 t => exact ⟨14,t,rfl⟩
  | ray15 t => exact ⟨15,t,rfl⟩
  | ray16 t => exact ⟨16,t,rfl⟩
  | ray17 t => exact ⟨17,t,rfl⟩
  | ray18 t => exact ⟨18,t,rfl⟩
  | ray19 t => exact ⟨19,t,rfl⟩
  | ray20 t => exact ⟨20,t,rfl⟩
  | ray21 t => exact ⟨21,t,rfl⟩
  | ray22 t => exact ⟨22,t,rfl⟩
  | ray23 t => exact ⟨23,t,rfl⟩
  | ray24 t => exact ⟨24,t,rfl⟩
  | ray25 t => exact ⟨25,t,rfl⟩
  | ray26 t => exact ⟨26,t,rfl⟩
  | ray27 t => exact ⟨27,t,rfl⟩
  | ray28 t => exact ⟨28,t,rfl⟩
  | ray29 t => exact ⟨29,t,rfl⟩
  | ray30 t => exact ⟨30,t,rfl⟩
  | ray31 t => exact ⟨31,t,rfl⟩
  | ray32 t => exact ⟨32,t,rfl⟩
  | ray33 t => exact ⟨33,t,rfl⟩
  | ray34 t => exact ⟨34,t,rfl⟩
  | ray35 t => exact ⟨35,t,rfl⟩
  | ray36 t => exact ⟨36,t,rfl⟩
  | ray37 t => exact ⟨37,t,rfl⟩
  | ray38 t => exact ⟨38,t,rfl⟩
  | ray39 t => exact ⟨39,t,rfl⟩
  | ray40 t => exact ⟨40,t,rfl⟩
  | ray41 t => exact ⟨41,t,rfl⟩
  | ray42 t => exact ⟨42,t,rfl⟩
  | ray43 t => exact ⟨43,t,rfl⟩

private def settled (a : ℤ) : Prop :=
  let y := (shortcutRationalNumeratorStep 1)^[301] a
  y=1 ∨ y=2

private instance (a : ℤ) : Decidable (settled a) := by unfold settled; infer_instance

private def finished (x : ℤ) : Prop := x=1 ∨ x=2
private instance (x : ℤ) : Decidable (finished x) := by unfold finished; infer_instance

/-- Twelve signed-numerator checkpoints at 24-clock intervals keep each
    finite kernel computation short. The last 13 clocks bring the total to 301. -/
private def checkpoints : Fin 44 → List (ℤ × ℤ) := ![
  [(144881759,5365991),(41303933,56659),(1308359,16154),(4607,175),(319234,1367),(3371,5),(971,1),(4,1),(1,1),(1,1),(1,1),(1,1)],
  [(61914172,20638057),(653741,653741),(559142,559142),(1970,1970),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)],
  [(257567570,1059949),(73429213,2719615),(2325971,2325986),(2729,24563),(189175,7006),(53936,17992),(191,22),(20,2),(1,2),(1,2),(1,2),(1,2)],
  [(36689879,1358885),(387401,1162214),(110447,36818),(3500,3500),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)],
  [(161137237,53712413),(1701415,189053),(5989,1455236),(22,190),(2,167),(2,433),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1)],
  [(13199269852,39597809528),(1254314159,1254314155),(119196292,13244033),(3775706,11327120),(358805,358805),(422,422),(5,5),(1,1),(1,1),(1,1),(1,1),(1,1)],
  [(2199878308,244430923),(5644413719,2580896),(59598146,1010),(1887853,98),(538208,1),(211,1),(8,1),(2,1),(2,1),(2,1),(2,1),(2,1)],
  [(3910894769,144847955),(1114945919,41294296),(105952259,5383),(3356182,1538),(956812,2),(1124,2),(13,2),(2,2),(2,2),(2,2),(2,2),(2,2)],
  [(1002366400,27063892778),(10583783,1175975),(9051911,4139),(286733,3554),(1010,350),(98,911),(1,10),(1,2),(1,2),(1,2),(1,2),(1,2)],
  [(4331568586,160428467),(5081789,1693930),(1448765,17891),(413026,22),(4373,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)],
  [(14649314096,180855730),(464036840,212180),(1633222,749),(17252,26),(61,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)],
  [(569218346,414960173824),(222602,486830540),(785,15421018),(233,162830),(1822,1721),(20,56),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)],
  [(609126833,5482141499),(6431642,57884750),(1833596,203731),(58082,6454),(205,49709),(2,1576),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1)],
  [(171755724230,19083969358),(5440594796,5440594787),(4653131305,4653131321),(11938932251,1326548036),(30632727500,518768),(35938262,1826),(10245539,182),(4007,479),(128,46),(2,1),(2,1),(2,1)],
  [(719843351213,8886954953),(22802011396,93835438),(722284543,990791),(16679038481,282464),(58703456,8954),(68872,854),(6551,28),(71,2),(566,2),(488,2),(2,2),(2,2)],
  [(101781169913,3769672960),(1074685391,1474192),(2757411143,420284),(21224768444,4438),(6050909135,425),(191670728,122),(18214291,2),(7123,2),(226,2),(2,2),(2,2),(2,2)],
  [(426573837755,1755447892),(121610727445,2059489),(3852184229,5284214),(29651623964,502156),(104361698,5305),(122438,505),(3881,49),(125,2),(334,2),(866,2),(2,2),(2,2)],
  [(434870315,951061377631),(4591703,10042051666),(145451,2862860075),(4616,90684965),(2,2872570),(2,272980),(2,8650),(2,31),(2,251),(2,650),(2,2),(2,2)],
  [(542693789,1186871315269),(17190560,112787260778),(544562,396965443),(71,4191473),(566,14753),(488,1403),(2,137),(2,1079),(2,35),(2,1),(2,1),(2,1)],
  [(1703437952,137978474096),(74018,485628302),(63317,46148804),(76,6016),(1,593),(1,4616),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2)],
  [(575393066,46606838344),(54679067,13287011579),(46764904,3787956508),(13332089,359965934),(34207277,140771),(40132,20),(17,1),(2,1),(2,1),(2,1),(2,1),(2,1)],
  [(635859242,51504598600),(248663,181275311),(70895,155037806),(545714,1637011),(215,17285),(566,1646),(488,161),(2,425),(2,122),(2,2),(2,2),(2,2)],
  [(2066235008,167365035632),(21816935,429422616665),(691081,40807625921),(7297,143626303),(695,505507),(206,5338),(1619,4576),(53,445),(2,1154),(2,2),(2,2),(2,2)],
  [(695748797,1521602617765),(66116353,144596460487),(18848933,123667786367),(5373596,105768297047),(1531948,1116784604),(5393,106126988),(172,1120574),(1,319462),(1,10124),(1,13),(1,2),(1,2)],
  [(695840633,507267821092),(816359,433846639936),(77578,169662707),(2459,199048),(18953,6311),(67,48593),(2,172),(2,1),(2,1),(2,1),(2,1),(2,1)],
  [(817257770,66197879368),(232989722,6290721998),(820034,48421911284),(233786,18936167),(2470,199943),(242,19001),(638,1808),(61,1),(1,1),(1,1),(1,1),(1,1)],
  [(2610430592,211444877936),(113428,20093407165),(404,636485839),(1,544361840),(1,51730204),(1,44242874),(1,1401455),(1,3595838),(1,341711),(1,32473),(1,344),(1,2)],
  [(2791829120,226138158704),(121310,580221785672),(933788,2042145506),(9860,2395844),(314,938),(4,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)],
  [(938190122,75993399880),(29718443,21664743182),(8472350,76251115),(2415365,7246072),(25514,76510),(91,2425),(719,168155),(23,47942),(2,169),(2,17),(2,2),(2,2)],
  [(1426592066453,1956916415),(45189232499,185963920),(159047782,654520),(5038055,2308),(12926573,1),(409468,1),(4324,1),(47,1),(377,1),(325,1),(1,1),(1,1)],
  [(190225432910,1712028896144),(54230829992,2008549259),(190870546,572611625),(24881,163244231),(21302,5170982),(54668,18200),(65,2),(2,2),(2,2),(2,2),(2,2),(2,2)],
  [(1780306972910,2442122048),(6265958932,2865094),(2450405,272281),(25874,107),(7379,283),(18953,244),(67,1),(2,1),(2,1),(2,1),(2,1),(2,1)],
  [(2631243050,213130687048),(27782729,60760824040),(97784,7920499),(27881,250897),(296,884),(1,263),(1,2051),(1,8),(1,2),(1,2),(1,2),(1,2)],
  [(2873107754,232721728072),(2457258524,199037935340),(25945663,233510953),(7396778,22190327),(2893,702911),(11,601174),(1,19045),(1,8),(1,2),(1,2),(1,2),(1,2)],
  [(8777980544,711016424048),(3432773,278054402),(108742,2935925),(31013,10334),(328,983),(890,94),(2308,251),(1,650),(1,2),(1,2),(1,2),(1,2)],
  [(2282403926654,3130869584),(72298230242,1224377),(254460467,116353),(8060381,33172),(255332,13),(2699,2),(86,2),(2,2),(2,2),(2,2),(2,2),(2,2)],
  [(9503574656,769789547120),(1238843,903115729),(485,85822237),(425,302060),(122,9569),(2,910),(2,10),(2,2),(2,2),(2,2),(2,2),(2,2)],
  [(281795963743,845387891227),(26778804443,8926268147),(848254837,2544764510),(8956541,241826573),(7660190,2553395),(727942,727946),(23060,69200),(82,82),(668,668),(577,577),(1,1),(1,1)],
  [(351665574895,1054996724683),(33418447636,100255342913),(4356274,1058574514),(137992,11177261),(13117,39340),(3743,3740),(356,121),(2,319),(2,92),(2,2),(2,2),(2,2)],
  [(450845220079,1352535660235),(1156771683872,128530187099),(452374163,109926921214),(14329565,94016264041),(151307,2978092276),(1598,283005301),(1376,996065),(2,2555696),(2,2999),(2,11),(2,1),(2,1)],
  [(95112716453,856014448072),(9038471669,3012823889),(858917438,858917438),(244866347,244866347),(2585491,2585491),(9100,9100),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)],
  [(74162152637,162192627815845),(21142678090,5137670774411),(223240972,162742668041),(63643157,46395846382),(671996,54431525),(7096,63859),(76,6074),(1,65),(1,2),(1,2),(1,2),(1,2)],
  [(243288941723774,333729686864),(5618042991812141,1611239),(59319702498350,5671),(16911286004720,542),(59520872074,20),(209489348,1),(6635864,1),(210203,1),(539342,1),(1383844,1),(4871,1),(53,1)],
  [(48057074908399,144171224725195),(3329210661814601,1522272822047),(316371746657864,144660149369),(10021502817611,41240752339),(952333953184,145150733),(124141835,510872),(3932363,1799),(373693,172),(319609,1),(820055,1),(8659,1),(92,1)]]

private def trace (x y : ℤ) : List (ℤ × ℤ) → Bool
  | [] => decide (finished ((shortcutRationalNumeratorStep 1)^[13] x) ∧
                  finished ((shortcutRationalNumeratorStep 1)^[13] y))
  | (u,v)::zs => decide ((shortcutRationalNumeratorStep 1)^[24] x=u ∧
                          (shortcutRationalNumeratorStep 1)^[24] y=v) && trace u v zs

private theorem trace_sound (x y : ℤ) (zs : List (ℤ × ℤ)) (ok : trace x y zs=true) :
    finished ((shortcutRationalNumeratorStep 1)^[24*zs.length+13] x) ∧
    finished ((shortcutRationalNumeratorStep 1)^[24*zs.length+13] y) := by
  induction zs generalizing x y with
  | nil => exact of_decide_eq_true ok
  | cons uv zs ih =>
    obtain ⟨u,v⟩ := uv
    obtain ⟨steps,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lo,hi⟩ : (shortcutRationalNumeratorStep 1)^[24] x=u ∧
        (shortcutRationalNumeratorStep 1)^[24] y=v := of_decide_eq_true steps
    simp only [List.length_cons,show 24*(zs.length+1)+13=(24*zs.length+13)+24 by omega,
      iterate_add_apply (shortcutRationalNumeratorStep 1) (24*zs.length+13) 24,lo,hi]
    exact ih _ _ rest



private theorem certified (i : Fin 44) :
    let a := (root i).1
    let s := (root i).2
    0<a ∧ a≤2^51 ∧ 0<s ∧ a%576=82 ∧ s%576=0 ∧ settled (a:ℤ) ∧ settled (9*(a:ℤ)-1) := by
  let a := (root i).1
  let s := (root i).2
  let zs := checkpoints i
  have check : ∀ idx : Fin 44, let a := (root idx).1; let s := (root idx).2
      0<a ∧ a≤2^51 ∧ 0<s ∧ a%576=82 ∧ s%576=0 ∧ (checkpoints idx).length=12 ∧
        trace (a:ℤ) (9*(a:ℤ)-1) (checkpoints idx)=true := by
    decide +kernel
  obtain ⟨ap,size,sp,r,f,len,each⟩ := check i
  have both := trace_sound (a:ℤ) (9*(a:ℤ)-1) zs each
  change zs.length=12 at len
  rw [len] at both
  exact ⟨ap,size,sp,r,f,both.1,both.2⟩

private theorem two_turn_at {a : ℤ} {j : ℕ} (hit : finished ((shortcutRationalNumeratorStep 1)^[j] a)) :
    Returns 1 a j 2 1 := by
  let y := (shortcutRationalNumeratorStep 1)^[j] a
  change y=1 ∨ y=2 at hit
  have localLoop : Returns 1 y 0 2 1 := by
    rcases hit with eq|eq <;> rw [eq] <;> decide
  obtain ⟨back,odds⟩ := localLoop
  change (shortcutRationalNumeratorStep 1)^[2] y=y at back
  change shortcutRationalOddCount 1 2 y=1 at odds
  refine ⟨?_,?_⟩
  · rw [add_comm j 2,iterate_add_apply]
    exact back
  · rw [count_append 1 a j 2,odds]

private theorem two_turn {a : ℤ} (hit : settled a) : Returns 1 a 301 2 1 :=
  two_turn_at (j:=301) hit

abbrev sourceStride : ℕ := 2^5781
abbrev helperStride : ℕ := 2^301*3^2740

private theorem margin {a s q : ℕ} (size : a≤2^51) (sp : 0<s) (qp : 0<q) :
    cap*(a+s*helperStride*q)<a+s*sourceStride*q := by
  have gap : cap*2^51+cap*helperStride<sourceStride := by decide +kernel
  have pos := Nat.mul_pos sp qp
  have bound := Nat.mul_lt_mul_of_pos_right gap pos
  rw [Nat.add_mul] at bound
  have first : cap*a≤cap*2^51*(s*q) := (Nat.mul_le_mul_left _ size).trans (Nat.le_mul_of_pos_right _ pos)
  have expr : cap*(a+s*helperStride*q)=cap*a+(cap*helperStride)*(s*q) := by ring
  have target : a+s*sourceStride*q=a+sourceStride*(s*q) := by ac_rfl
  rw [expr,target]
  omega

private theorem purchase {a s j p o : ℕ} (ap : 0<a)
    (r : a%576=82) (f : s%576=0) (lo : Returns 1 (a:ℤ) j p o)
    (hi : Returns 1 (9*(a:ℤ)-1) j p o) (q : ℕ)
    (budget : cap*(a+s*(2^j*3^o)*q)<a+s*2^(j+p)*q) :
    let b := a+s*2^(j+p)*q
    parent (2*(b/576))=b ∧ ∀ extra : ℕ → Prop, Paid (cost extra) (2*(b/576)) := by
  let b := a+s*2^(j+p)*q
  let c := a+s*(2^j*3^o)*q
  have phase (t : ℕ) : (a+s*t)%576=82 := by
    rw [Nat.add_mod,Nat.mul_mod,r,f]; simp
  have bp : 0<b := Nat.add_pos_left ap _
  have cp : 0<c := Nat.add_pos_left ap _
  have br : b%576=82 := by dsimp only [b]; rw [Nat.mul_assoc]; exact phase _
  have cr : c%576=82 := by dsimp only [c]; rw [Nat.mul_assoc]; exact phase _
  have address {n : ℕ} (h : n%576=82) : parent (2*(n/576))=n ∧ n%9=1 := by
    unfold parent
    omega
  have addr := (address br).1
  let w : ℤ := (s:ℤ)*(q:ℤ)
  have B : (1:ℤ)*(b:ℤ)=(a:ℤ)+(2:ℤ)^(j+p)*w := by dsimp only [b,w]; push_cast; ring
  have C : (1:ℤ)*(c:ℤ)=(a:ℤ)+(2:ℤ)^j*(3^o*w) := by dsimp only [c,w]; push_cast; ring
  have left := arm (b:=b) (c:=c) (t:=w) (by decide) lo B C
  have highCast (u : ℕ) (pos : 0<u) : ((9*u-1:ℕ):ℤ)=9*(u:ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast <;> rfl
  have right : Row314SmallerTransfers.Meets (9*b-1) (9*c-1) := by
    apply arm (t:=9*w) (by decide) hi
    · rw [highCast b bp]
      change 1*(9*(b:ℤ)-1)=9*(a:ℤ)-1+2^(j+p)*(9*w)
      linear_combination 9*B
    · rw [highCast c cp]
      change 1*(9*(c:ℤ)-1)=9*(a:ℤ)-1+2^j*(3^o*(9*w))
      linear_combination 9*C
  refine ⟨addr,?_⟩
  intro extra
  have price := ((Row314BatchRationalDiscount.upper_price extra cr).trans_lt budget).trans_le
    (Row314BatchMixedPrice.physical extra br)
  refine Or.inr (Or.inr (Or.inl ⟨c,cp,(address cr).2,?_,?_,?_⟩))
  · change cost extra c<cost extra (parent (2*(b/576)))
    rw [addr]
    exact price
  · change Row314SmallerTransfers.Meets (parent (2*(b/576))) c
    rw [addr]
    exact left
  · change Row314SmallerTransfers.Meets (9*parent (2*(b/576))-1) (9*c-1)
    rw [addr]
    exact right

/-- All 44 actual direct Shield rays use the same positive chart parameters.
    The comparison index is explicit, and every Batch promotion can pay. -/
theorem paid (i : Fin 44) (q : ℕ) (hq : 0<q) :
    let b := (root i).1+(root i).2*sourceStride*q
    parent (2*(b/576))=b ∧ ∀ extra : ℕ → Prop, Paid (cost extra) (2*(b/576)) := by
  obtain ⟨ap,size,sp,r,f,lo,hi⟩ := certified i
  exact purchase ap r f (Row314RationalLoopPowers.repeated (two_turn lo) 2740)
    (Row314RationalLoopPowers.repeated (two_turn hi) 2740) q (margin size sp hq)

#print axioms on_root
#print axioms all_roots
#print axioms paid
end CollatzConjecture.Row314RationalDirect44

