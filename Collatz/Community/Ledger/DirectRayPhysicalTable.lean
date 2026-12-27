import Collatz.Community.Ledger.DirectRayWalletContact
namespace CollatzConjecture.DirectRayPhysicalTable
open ThreeHeightSixGateCertificates (Form value)
open DirectRayWalletContact (Entry checked)
open ThreeLowPairRank (Q)
set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

def ray : Fin 44 → Form
  | 0 => ⟨169400530,143327232⟩
  | 1 => ⟨217176274,143327232⟩
  | 2 => ⟨301156498,254803968⟩
  | 3 => ⟨386091154,254803968⟩
  | 4 => ⟨5086988434,4831838208⟩
  | 5 => ⟨5144340754,2579890176⟩
  | 6 => ⟨23149533394,11609505792⟩
  | 7 => ⟨41154726034,20639121408⟩
  | 8 => ⟨94931992018,77309411328⟩
  | 9 => ⟨136744552594,77309411328⟩
  | 10 => ⟨154156157074,77309411328⟩
  | 11 => ⟨161728380370,154618822656⟩
  | 12 => ⟨173067324562,97844723712⟩
  | 13 => ⟨200822465746,173946175488⟩
  | 14 => ⟨280554874066,173946175488⟩
  | 15 => ⟨357017716882,309237645312⟩
  | 16 => ⟨498764220562,309237645312⟩
  | 17 => ⟨1112012375698,660451885056⟩
  | 18 => ⟨1387729143442,1174136684544⟩
  | 19 => ⟨1451960903314,1391569403904⟩
  | 20 => ⟨1471344879250,1391569403904⟩
  | 21 => ⟨1625963701906,1391569403904⟩
  | 22 => ⟨1761198548626,1391569403904⟩
  | 23 => ⟨1779108038290,1174136684544⟩
  | 24 => ⟨1779342873490,1391569403904⟩
  | 25 => ⟨2089820169874,1391569403904⟩
  | 26 => ⟨2225055016594,1391569403904⟩
  | 27 => ⟨2379673839250,1391569403904⟩
  | 28 => ⟨2399057815186,1391569403904⟩
  | 29 => ⟨5004055690642,2972033482752⟩
  | 30 => ⟨6005282197906,4696546738176⟩
  | 31 => ⟨6244781145490,5283615080448⟩
  | 32 => ⟨6728384849554,4174708211712⟩
  | 33 => ⟨7346860140178,4174708211712⟩
  | 34 => ⟨7482094986898,4174708211712⟩
  | 35 => ⟨8005986172306,5283615080448⟩
  | 36 => ⟨8100570277522,4174708211712⟩
  | 37 => ⟨8896099005586,5283615080448⟩
  | 38 => ⟨11101833147538,9393093476352⟩
  | 39 => ⟨14232864306322,9393093476352⟩
  | 40 => ⟨27023769890578,21134460321792⟩
  | 41 => ⟨189640977565330,95105071448064⟩
  | 42 => ⟨853384399043986,427972821516288⟩
  | _ => ⟨1517127820522642,760840571584512⟩

def index : Fin 29 → Fin 44
  | 0 => 4
  | 1 => 8
  | 2 => 9
  | 3 => 10
  | 4 => 11
  | 5 => 12
  | 6 => 19
  | 7 => 20
  | 8 => 21
  | 9 => 22
  | 10 => 24
  | 11 => 25
  | 12 => 26
  | 13 => 27
  | 14 => 28
  | 15 => 29
  | 16 => 30
  | 17 => 31
  | 18 => 32
  | 19 => 33
  | 20 => 34
  | 21 => 35
  | 22 => 36
  | 23 => 37
  | 24 => 38
  | 25 => 39
  | 26 => 40
  | 27 => 42
  | _ => 43

structure Template where
  helper : Form
  crossed : Bool
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  gain : ℕ

def template : Fin 29 → Template
  | 0 => ⟨⟨119226286,113246208⟩,true,20,13,29,22,42⟩
  | 1 => ⟨⟨938658610,764411904⟩,false,31,18,30,17,101⟩
  | 2 => ⟨⟨570412324,322486272⟩,true,19,0,25,6,239⟩
  | 3 => ⟨⟨101731348,51018336⟩,true,31,3,28,0,1515⟩
  | 4 => ⟨⟨11371526740,10871635968⟩,false,32,25,31,24,14⟩
  | 5 => ⟨⟨38459405476,21743271936⟩,false,27,28,25,26,4⟩
  | 6 => ⟨⟨1595171890,1528823808⟩,false,32,19,28,15,910⟩
  | 7 => ⟨⟨1616467762,1528823808⟩,false,32,19,27,14,910⟩
  | 8 => ⟨⟨1786337074,1528823808⟩,false,32,19,27,14,910⟩
  | 9 => ⟨⟨1934910514,1528823808⟩,false,32,19,28,15,910⟩
  | 10 => ⟨⟨500440183138,391378894848⟩,true,25,20,19,14,3⟩
  | 11 => ⟨⟨2295945010,1528823808⟩,false,32,19,27,14,910⟩
  | 12 => ⟨⟨2444518450,1528823808⟩,false,32,19,28,15,910⟩
  | 13 => ⟨⟨2614387762,1528823808⟩,false,32,19,28,15,910⟩
  | 14 => ⟨⟨2635683634,1528823808⟩,false,32,19,27,14,910⟩
  | 15 => ⟨⟨988455445048,587068342272⟩,false,17,21,17,21,5⟩
  | 16 => ⟨⟨166813394383,130459631616⟩,true,26,24,15,13,36⟩
  | 17 => ⟨⟨616768508188,521838526464⟩,false,17,20,17,20,10⟩
  | 18 => ⟨⟨7392024370,4586471424⟩,false,32,19,27,14,910⟩
  | 19 => ⟨⟨8071501618,4586471424⟩,false,32,19,27,14,910⟩
  | 20 => ⟨⟨8220075058,4586471424⟩,false,32,19,28,15,910⟩
  | 21 => ⟨⟨790714683676,521838526464⟩,false,17,20,17,20,10⟩
  | 22 => ⟨⟨8899552306,4586471424⟩,false,32,19,28,15,910⟩
  | 23 => ⟨⟨791657247934,470184984576⟩,false,13,0,16,3,11⟩
  | 24 => ⟨⟨351665574895,297538935552⟩,false,24,0,32,8,31⟩
  | 25 => ⟨⟨450845220079,297538935552⟩,false,24,0,32,8,31⟩
  | 26 => ⟨⟨17833634335,13947137604⟩,false,28,0,28,0,1515⟩
  | 27 => ⟨⟨84284878917916,42268920643584⟩,false,17,20,17,20,10⟩
  | _ => ⟨⟨48057074908399,24100653779712⟩,false,24,0,32,8,31⟩

def entry (i : Fin 29) : Entry :=
  let z := template i
  ⟨ray (index i),z.helper,z.crossed,z.a,z.b,z.c,z.d⟩

private theorem numeric (i : Fin 29) : checked (entry i)=true ∧ 3≤(template i).gain ∧
    (template i).gain*(entry i).helper.constant<(entry i).buyer.constant ∧
    (template i).gain*(entry i).helper.slope≤(entry i).buyer.slope := by
  fin_cases i <;> decide +kernel

theorem contraction (i : Fin 29) (t : ℕ) :
    3≤(template i).gain ∧ (template i).gain*value (entry i).helper t<value (ray (index i)) t := by
  obtain ⟨_,g,l,r⟩ := numeric i
  refine ⟨g,?_⟩
  change (template i).gain*((entry i).helper.constant+(entry i).helper.slope*t)
    <(entry i).buyer.constant+(entry i).buyer.slope*t
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ r)

theorem comparison (i : Fin 29) (t : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Q P (value (ray (index i)) t) ↔ Q P (value (entry i).helper t) :=
  DirectRayWalletContact.comparison (numeric i).1 t inv

theorem physical (i : Fin 29) (t : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith id P (value (ray (index i)) t)) :
    Q P (value (ray (index i)) t) := by
  apply DirectRayWalletContact.pay (r:=entry i) (numeric i).1 t inv _ below
  obtain ⟨three,small⟩ := contraction i t
  exact (Nat.le_mul_of_pos_left _ (show 0<(template i).gain by omega)).trans_lt small

#print axioms contraction
#print axioms comparison
#print axioms physical
end CollatzConjecture.DirectRayPhysicalTable
