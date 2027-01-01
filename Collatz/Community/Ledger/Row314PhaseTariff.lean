import Collatz.Community.Ledger.Row314CycleBlock
import Collatz.Community.Ledger.Row314CycleDeck
import Collatz.Community.Ledger.Row314SmallCycles
import Collatz.Community.Ledger.Row314BasinMinimum
import Collatz.Community.Ledger.Row314Ray29Window

namespace CollatzConjecture.Row314PhaseTariff
open ThreeHeightSixGateCertificates (Form value upper)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L original_buyer)
open Row314PositiveFloor (Ticket Pool cheap)
open Row314SmallCycles (Dip no_dip dipC)
open Row314CycleBlock (Match labels)
open Row314CycleDeck (Permit inside pair donor via127)
open Row314FloorTable (sub subst_value)
open Row314UnitCore (lift_to_unit)
open Row314OrbitRank (Origin)
open Row314BasinMinimum (Along)
open Row314UnitContacts (near29 near40 price29)
open Row314Ray29Transfer (B)
open Row314Ray40Price (buyer)
open ThreeLowPairRank (Q)
set_option maxRecDepth 72000
set_option maxHeartbeats 58000000
set_option exponentiation.threshold 8192

def Pay (a f d x : ℕ) : Prop :=
  ∀ {P : ℕ → Prop} {R m : ℕ}, Inv P → Pool P R → L*m ≤ R → x+a ≤ f*m → Dip P d x

/-- An inequality between affine forms, after adding the two constants. -/
def Bound (j : ℕ) (x : Form) (s i : ℕ) (y : Form) (t : ℕ) : Prop :=
  j*x.constant+s ≤ i*y.constant+t ∧ j*x.slope ≤ i*y.slope

instance (j : ℕ) (x : Form) (s i : ℕ) (y : Form) (t : ℕ) :
    Decidable (Bound j x s i y t) := by unfold Bound;infer_instance

def End (a f d : ℕ) (x y : Form) : Prop :=
  0 < y.constant ∧
  (Bound (d*3) y (d+1) 2 x 0 ∨
    ((y.constant+5)%2^86=0 ∧ y.slope%2^86=0 ∧
      Bound f y 0 1 x a ∧ Bound d y 0 2863311530 x 0))

instance (a f d : ℕ) (x y : Form) : Decidable (End a f d x y) := by unfold End;infer_instance

def Check (a f d : ℕ) (x y c : Form) (back : Bool) (i j g h : ℕ) : Prop :=
  0<f ∧ 0<d ∧ 0<c.constant ∧ Bound f c 1 (2^30) x (2^30*a) ∧
    Match x (if back then upper c else c) i j ∧
    Match y (if back then c else upper c) g h ∧ End a f d x y

instance (a f d : ℕ) (x y c : Form) (back : Bool) (i j g h : ℕ) :
    Decidable (Check a f d x y c back i j g h) := by unfold Check;infer_instance

variable {x y c : Form} {a f d i j g h k r m n R : ℕ} {P : ℕ → Prop} {back : Bool}

theorem at_value (l : Bound j x g i y h) (t : ℕ) :
    j*value x t+g ≤ i*value y t+h := by
  have b := Nat.mul_le_mul_right t l.2
  have p := l.1
  simp only [value,Nat.mul_add,Nat.mul_assoc] at b ⊢
  omega

theorem one (inv : Inv P) (l : Bound (d*3) y (d+1) 2 x 0) (p : 0<y.constant)
    (hit : P (value x n) ↔ P (value y n)) : Dip P d (value x n) := by
  have bound := at_value l n
  have eq : d*(3*value y n+1) < 2*value x n := by
    rw [Nat.mul_add,mul_one,←Nat.mul_assoc]
    omega
  obtain ⟨z,pos,unit,le,e⟩ := lift_to_unit inv (show 0 < value y n by unfold value;omega)
  have lt := (Nat.mul_le_mul_left d le).trans_lt eq
  rw [Nat.mul_left_comm d 2] at lt
  exact ⟨z,pos,Nat.lt_of_mul_lt_mul_left lt,unit,hit.trans e⟩

theorem next_five (inv : Inv P) (pool : Pool P R) (fit : L*m ≤ R)
    (fp : 0<f) (dp : 0<d) (limit : value x n+a ≤ f*m) (small : Bound f y 0 1 x a)
    (le : Bound d y 0 2863311530 x 0) (const : (y.constant+5)%2^86=0)
    (span : y.slope%2^86=0) (hit : P (value x n) ↔ P (value y n)) : Dip P d (value x n) := by
  have b := at_value small n
  simp only [Nat.add_zero,one_mul] at b
  have low := Nat.le_of_mul_le_mul_left (b.trans limit) fp
  have cash := (Nat.mul_le_mul_left L low).trans fit
  have near : 2^86 ∣ value y n+5 := by
    rw [value,Nat.add_right_comm]
    exact dvd_add (Nat.dvd_of_mod_eq_zero const) (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero span) _)
  obtain ⟨z,p,s,u,e⟩ := dipC (x:=value y n) inv pool (by rw [one_mul];exact cash) near
  have l := at_value le n
  simp only [Nat.add_zero] at l
  have strict := (Nat.mul_lt_mul_of_pos_left s dp).trans_le l
  rw [Nat.mul_left_comm d 2863311530] at strict
  exact ⟨z,p,Nat.lt_of_mul_lt_mul_left strict,u,hit.trans e⟩

theorem pay (ok : Check a f d x y c back i j g h)
    (ticket : Ticket (value c n)) : Pay a f d (value x n) := by
  obtain ⟨fp,dp,cp,low,left,right,exit⟩ := ok
  intro P R m inv pool fit limit
  have fee : value c n < 2^30*m := by
    have l := at_value low n
    have u := Nat.mul_le_mul_left (2^30) limit
    rw [Nat.mul_add,Nat.mul_left_comm (2^30) f] at u
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_succ_le (l.trans u))
  have q := cheap pool ticket fee fit
  unfold Q at q
  rw [←upper_value c n cp] at q
  have hit : P (value x n) ↔ P (value y n) := by
    have e := labels inv left n
    have r := labels inv right n
    cases back
    · exact e.trans (q.trans r.symm)
    exact e.trans (q.symm.trans r.symm)
  obtain ⟨p,l|⟨const,span,b,e⟩⟩ := exit
  · exact one inv l p hit
  exact next_five inv pool fit fp dp limit b e const span hit

def Chart (a f d k r : ℕ) : Prop :=
  ∀ t, Pay a f d (2^124*(r+k*t)-a)

theorem combine (lo : Chart a f d (3*k) r)
    (mid : Chart a f d (3*k) (r+k)) (hi : Chart a f d (3*k) (r+2*k)) :
    Chart a f d k r := by
  intro t
  have step (j s : ℕ) (eq : t=j+3*s) : r+k*t=r+j*k+3*k*s := by rw [eq];ring
  rcases (show t=0+3*(t/3) ∨ t=1+3*(t/3) ∨ t=2+3*(t/3) by omega) with l|l|l
  · rw [step _ _ l,zero_mul,add_zero]
    intro G F M inv pay fit l
    exact lo (t/3) inv pay fit l
  · rw [step _ _ l,one_mul]
    intro G F M inv pay fit l
    exact mid (t/3) inv pay fit l
  rw [step _ _ l]
  intro G F M inv pay fit l
  exact hi (t/3) inv pay fit l

def input (a k r : ℕ) : Form := ⟨2^124*r-a,2^124*k⟩

theorem leaf (a f d k r : ℕ) (gate : Permit) (u y : Form) (back : Bool) (i j g h : ℕ)
    (low : a ≤ 2^124*r)
    (ok : Check a f d (input a k r) y (sub gate.form u) back i j g h) :
    Chart a f d k r := by
  intro t
  have eq : 2^124*(r+k*t)-a=value (input a k r) t := by
    rw [Nat.mul_add,←Nat.mul_assoc (2^124) k t]
    change 2^124*r+2^124*k*t-a=2^124*r-a+2^124*k*t
    omega
  rw [eq]
  apply pay ok
  rw [subst_value]
  exact gate.paid _

theorem drop {x : ℕ} (c : Chart a f d 1 1)
    (dv : 2^124 ∣ x+a) (ap : 0<a) : Pay a f d x := by
  obtain ⟨w,e⟩ := dv
  have p : 0<w := by
    by_contra! l
    rw [show w=0 by omega,mul_zero] at e
    omega
  have h : x=2^124*(1+1*(w-1))-a := by
    rw [one_mul,show 1+(w-1)=w by omega,← e,Nat.add_sub_cancel]
  rw [h]
  intro G F M inv pay fit l
  exact c (w-1) inv pay fit l

theorem excluded {b z : ℕ} (c : Chart a f d 1 1) (ap : 0<a)
    (q : Origin old b n) (hit : Along old b n z) (fit : L*m ≤ old b)
    (low : z+a ≤ f*m) (size : z ≤ d*n) : ¬2^124 ∣ z+a := by
  obtain ⟨P,i,pool,_,s⟩ := q.obstruction
  intro dv
  exact no_dip s (hit P i pool) size (drop c dv ap i pool fit low)

#print axioms at_value
#print axioms one
#print axioms next_five
#print axioms pay
#print axioms combine
#print axioms leaf
#print axioms drop
#print axioms excluded
end CollatzConjecture.Row314PhaseTariff

namespace CollatzConjecture.Row314PhaseReduction
open Row314PhaseTariff (Chart leaf combine Pay excluded)
open Row314CycleDeck (Permit inside pair via127 donor)
open Row314CriticalOriginal (old L original_buyer)
open Row314OrbitRank (Origin)
open Row314BasinMinimum (Along path_iff)
open Row314UnitContacts (near29 near40 price29)
open Row314Ray29Transfer (B)
open Row314Ray40Price (buyer)
open Row314Ray29Window (Exit x y)
open Row314PositiveFloor (Pool)
set_option maxRecDepth 90000
set_option maxHeartbeats 46000000
set_option exponentiation.threshold 8192

def g0 : Permit := inside .b41472_22194Path 0 ⟨161613874,301989888⟩ (by decide +kernel) (by decide +kernel)
def g6 : Permit := pair .of729_76 0 .of81_64 0 ⟨76,128⟩ ⟨363824434,603979776⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g7 : Permit := inside .b41472_28338Path 0 ⟨412706098,603979776⟩ (by decide +kernel) (by decide +kernel)
def g8 : Permit := inside .b41472_31204Path 0 ⟨454445362,603979776⟩ (by decide +kernel) (by decide +kernel)
def g9 : Permit := inside .b124416_46258Path 0 ⟨378947890,1019215872⟩ (by decide +kernel) (by decide +kernel)
def g13 : Permit := pair .of729_76 0 .of81_28 0 ⟨84,256⟩ ⟨401573170,1207959552⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g14 : Permit := pair .of729_220 0 .of81_64 0 ⟨60,128⟩ ⟨578518066,1207959552⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g15 : Permit := inside .b41472_21682Path 10 ⟨631542322,1207959552⟩ (by decide +kernel) (by decide +kernel)
def g16 : Permit := inside .b41472_23140Path 0 ⟨674009650,1207959552⟩ (by decide +kernel) (by decide +kernel)
def g22 : Permit := inside .b124416_37554Path 0 ⟨729231922,2415919104⟩ (by decide +kernel) (by decide +kernel)
def g26 : Permit := pair .of729_76 0 .of2187_20 12 ⟨176,1024⟩ ⟨835683634,4831838208⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g28 : Permit := pair .of729_76 0 .of2187_492 15 ⟨381,1024⟩ ⟨1802994994,4831838208⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g361 : Permit := pair .of729_357 0 .of243_125 1 ⟨342,2048⟩ ⟨38785683250,231928233984⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g382 : Permit := pair .of729_114 0 .of243_125 1 ⟨1024,2048⟩ ⟨116095094578,231928233984⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g775 : Permit := pair .of729_413 0 .of729_573 0 ⟨1608,32768⟩ ⟨45541020466,927712935936⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g810 : Permit := pair .of729_170 0 .of729_573 0 ⟨12530,32768⟩ ⟨354778665778,927712935936⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g840 : Permit := pair .of729_656 0 .of729_573 0 ⟨23453,32768⟩ ⟨664016311090,927712935936⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
def g1442 : Permit := pair .of729_220 0 .of243_78 2 ⟨195221,262144⟩ ⟨1842348784690,2473901162496⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem part17_3_3 : Chart 17 48 699050 3 3 :=
  leaf 17 48 699050 3 3 g8 ⟨1329227995784915872903807060280344575,1329227995784915872903807060280344576⟩ ⟨996920996838686904677855295210258427,996920996838686904677855295210258432⟩ false
    66 88 84 112 (by decide +kernel) (by decide +kernel)

theorem part17_3_1 : Chart 17 48 699050 3 1 :=
  leaf 17 48 699050 3 1 g0 ⟨221537999297485978817301176713390762,664613997892457936451903530140172288⟩ ⟨20282409603651670423947251286015,60847228810955011271841753858048⟩ false
    55 75 28 68 (by decide +kernel) (by decide +kernel)

theorem part17_9_8 : Chart 17 48 699050 9 8 :=
  leaf 17 48 699050 9 8 g6 ⟨2363071992506517107384545884942834801,2658455991569831745807614120560689152⟩ ⟨1329227995784915872903807060280344571,1495381495258030357016782942815387648⟩ true
    55 78 102 132 (by decide +kernel) (by decide +kernel)

theorem part17_9_5 : Chart 17 48 699050 9 5 :=
  leaf 17 48 699050 9 5 g14 ⟨738459997658286596057670589044635875,1329227995784915872903807060280344576⟩ ⟨396140812571321687967719751679,713053462628379038341895553024⟩ false
    77 100 42 93 (by decide +kernel) (by decide +kernel)

theorem part17_27_20 : Chart 17 48 699050 27 20 :=
  leaf 17 48 699050 27 20 g9 ⟨7876906641688390357948486283142782672,10633823966279326983230456482242756608⟩ ⟨1511157274518286468382719,2040062320599686732316672⟩ false
    66 87 76 145 (by decide +kernel) (by decide +kernel)

theorem part17_27_2 : Chart 17 48 699050 27 2 :=
  leaf 17 48 699050 27 2 g8 ⟨196922666042209758948712157078569566,2658455991569831745807614120560689152⟩ ⟨309485009821345068724781055,4178047632588158427784544256⟩ false
    44 67 57 117 (by decide +kernel) (by decide +kernel)

theorem part17_81_38 : Chart 17 48 699050 81 38 :=
  leaf 17 48 699050 81 38 g775 ⟨19487138827093674062632973877566780,41538374868278621028243970633760768⟩ ⟨367513449162847269110677503,783383931110279705209602048⟩ false
    66 92 64 131 (by decide +kernel) (by decide +kernel)

theorem part17_81_65 : Chart 17 48 699050 81 65 :=
  leaf 17 48 699050 81 65 g840 ⟨33333263783186547738714297422153702,41538374868278621028243970633760768⟩ ⟨628641426199607170847211519,783383931110279705209602048⟩ false
    66 92 64 131 (by decide +kernel) (by decide +kernel)

theorem part17_81_11 : Chart 17 48 699050 81 11 :=
  leaf 17 48 699050 81 11 g810 ⟨5641013871000800386551650332979857,41538374868278621028243970633760768⟩ ⟨106385472126087367374143487,783383931110279705209602048⟩ false
    66 92 64 131 (by decide +kernel) (by decide +kernel)

theorem chart17 : Chart 17 48 699050 1 1 :=
  (combine (k:=1) (r:=1)
    part17_3_1
    (combine (k:=3) (r:=2)
    (combine (k:=9) (r:=2)
    part17_27_2
    (combine (k:=27) (r:=11)
    part17_81_11
    part17_81_38
    part17_81_65)
    part17_27_20)
    part17_9_5
    part17_9_8)
    part17_3_3)


theorem part5_3_3 : Chart 5 2 5461 3 3 :=
  leaf 5 2 5461 3 3 g6 ⟨42535295865117307932921825928971026431,42535295865117307932921825928971026432⟩ ⟨31901471898837980949691369446728269819,31901471898837980949691369446728269824⟩ true
    57 84 75 103 (by decide +kernel) (by decide +kernel)

theorem part5_3_2 : Chart 5 2 5461 3 2 :=
  leaf 5 2 5461 3 2 g22 ⟨1772303994379887830538409413707126101,2658455991569831745807614120560689152⟩ ⟨21267647932558653966460912964485513211,31901471898837980949691369446728269824⟩ false
    51 76 66 92 (by decide +kernel) (by decide +kernel)

theorem part5_9_7 : Chart 5 2 5461 9 7 :=
  leaf 5 2 5461 9 7 g15 ⟨33083007895091239503383642389199687224,42535295865117307932921825928971026432⟩ ⟨9304595970494411110326649421962412027,11963051962064242856134263542523101184⟩ false
    30 58 99 131 (by decide +kernel) (by decide +kernel)

theorem part5_9_1 : Chart 5 2 5461 9 1 :=
  leaf 5 2 5461 9 1 g7 ⟨2363071992506517107384545884942834801,21267647932558653966460912964485513216⟩ ⟨309485009821345068724781055,2785365088392105618523029504⟩ false
    48 74 62 124 (by decide +kernel) (by decide +kernel)

theorem part5_27_13 : Chart 5 2 5461 27 13 :=
  leaf 5 2 5461 27 13 g26 ⟨5119989317097453732666516084042808737,10633823966279326983230456482242756608⟩ ⟨138239711561631250781995934269155835899,287113247089541828547222325020554428416⟩ false
    54 82 72 101 (by decide +kernel) (by decide +kernel)

theorem part5_27_22 : Chart 5 2 5461 27 22 :=
  leaf 5 2 5461 27 22 g16 ⟨69316778446857835149946679291656487518,85070591730234615865843651857942052864⟩ ⟨57115265443883103913835459621421055,70096007590220172985161700444471296⟩ true
    27 56 21 63 (by decide +kernel) (by decide +kernel)

theorem part5_81_4 : Chart 5 2 5461 81 4 :=
  leaf 5 2 5461 81 4 g13 ⟨1050254218891785381059798171085704356,21267647932558653966460912964485513216⟩ ⟨4951760157141521099596496895,100273143182115802266829062144⟩ true
    42 69 58 119 (by decide +kernel) (by decide +kernel)

theorem part5_81_31 : Chart 5 2 5461 81 31 :=
  leaf 5 2 5461 81 31 g28 ⟨65115761571290693625707486607313670093,170141183460469231731687303715884105728⟩ ⟨1199254413057712141308526591,3133535724441118820838408192⟩ true
    57 89 68 139 (by decide +kernel) (by decide +kernel)

theorem part5_243_58 : Chart 5 2 5461 243 58 :=
  leaf 5 2 5461 243 58 g382 ⟨2538114362321814670894512246790452194,10633823966279326983230456482242756608⟩ ⟨77095223755525120628420809496259985403,323002402975734557115625115648123731968⟩ false
    51 83 120 156 (by decide +kernel) (by decide +kernel)

theorem part5_243_139 : Chart 5 2 5461 243 139 :=
  leaf 5 2 5461 243 139 g361 ⟨6082722351081590331971331074204704397,10633823966279326983230456482242756608⟩ ⟨184762691414103306333629181378967896059,323002402975734557115625115648123731968⟩ false
    51 83 120 156 (by decide +kernel) (by decide +kernel)

theorem part5_243_220 : Chart 5 2 5461 243 220 :=
  leaf 5 2 5461 243 220 g1442 ⟨300854073120042687282754684425592393,332306998946228968225951765070086144⟩ ⟨146215079536340746019418776630837903355,161501201487867278557812557824061865984⟩ true
    21 53 111 148 (by decide +kernel) (by decide +kernel)

theorem chart5 : Chart 5 2 5461 1 1 :=
  (combine (k:=1) (r:=1)
    (combine (k:=3) (r:=1)
    part5_9_1
    (combine (k:=9) (r:=4)
    (combine (k:=27) (r:=4)
    part5_81_4
    part5_81_31
    (combine (k:=81) (r:=58)
    part5_243_58
    part5_243_139
    part5_243_220))
    part5_27_13
    part5_27_22)
    part5_9_7)
    part5_3_2
    part5_3_3)


variable {n t z : ℕ}

theorem fall17 (dv : 2^124 ∣ z+17) : Pay 17 48 699050 z := by
  intro G F M inv pay fit l
  exact Row314PhaseTariff.drop chart17 dv (by decide) inv pay fit l

theorem on29_17 (q : Origin old (B t) n) (hit : Along old (B t) n z)
    (limit : z+17 ≤ 6528*n) : ¬2^124 ∣ z+17 := by
  have low := Row314JointUnit.near_bound q (near29 t)
  exact excluded chart17 (by decide) q hit (price29 t).symm.le (by omega) (by omega)

theorem on40_17 (q : Origin old (buyer t) n) (hit : Along old (buyer t) n z)
    (limit : z+17 ≤ 72720*n) : ¬2^124 ∣ z+17 := by
  have low := Row314JointUnit.near_bound q (near40 t)
  exact excluded chart17 (by decide) q hit (original_buyer t).symm.le (by omega) (by omega)

theorem exit29_17 (hit : Along old (B t) (x t) z)
    (limit : z+17 ≤ 349488*y t) (dv : 2^124 ∣ z+17) : Exit t (y t) := by
  have i := Row314BasinMinimum.inv old (B t) (x t)
  have pool : Pool (Along old (B t) (x t)) (old (B t)) :=
    Row314BasinMinimum.below old (B t) (x t)
  have l := (Row314Ray29Window.exact_size t).2.2.2.2.2.2.1
  obtain ⟨u,p,s,v,e⟩ := fall17 dv i pool (price29 t).symm.le (by omega)
  exact ⟨u,p,v,by omega,path_iff.mpr (e.mp hit)⟩

theorem fall5 (dv : 2^124 ∣ z+5) : Pay 5 2 5461 z := by
  intro G F M inv pay fit l
  exact Row314PhaseTariff.drop chart5 dv (by decide) inv pay fit l

theorem on29_5 (q : Origin old (B t) n) (hit : Along old (B t) n z)
    (limit : z+5 ≤ 272*n) : ¬2^124 ∣ z+5 := by
  have low := Row314JointUnit.near_bound q (near29 t)
  exact excluded chart5 (by decide) q hit (price29 t).symm.le (by omega) (by omega)

theorem on40_5 (q : Origin old (buyer t) n) (hit : Along old (buyer t) n z)
    (limit : z+5 ≤ 3030*n) : ¬2^124 ∣ z+5 := by
  have low := Row314JointUnit.near_bound q (near40 t)
  exact excluded chart5 (by decide) q hit (original_buyer t).symm.le (by omega) (by omega)

theorem exit29_5 (hit : Along old (B t) (x t) z)
    (limit : z+5 ≤ 5461*y t) (dv : 2^124 ∣ z+5) : Exit t (y t) := by
  have i := Row314BasinMinimum.inv old (B t) (x t)
  have pool : Pool (Along old (B t) (x t)) (old (B t)) :=
    Row314BasinMinimum.below old (B t) (x t)
  have l := (Row314Ray29Window.exact_size t).2.2.2.2.2.2.1
  obtain ⟨u,p,s,v,e⟩ := fall5 dv i pool (price29 t).symm.le (by omega)
  exact ⟨u,p,v,by omega,path_iff.mpr (e.mp hit)⟩

#print axioms chart17
#print axioms chart5
#print axioms fall17
#print axioms on29_17
#print axioms on40_17
#print axioms exit29_17
#print axioms fall5
#print axioms on29_5
#print axioms on40_5
#print axioms exit29_5
end CollatzConjecture.Row314PhaseReduction
