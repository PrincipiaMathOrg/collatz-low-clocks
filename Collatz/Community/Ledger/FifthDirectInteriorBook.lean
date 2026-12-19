import Collatz.Community.Ledger.FifthCarryAxis
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314SmallerTransfers
namespace CollatzConjecture.FifthDirectInteriorBook
open Function
open FifthCarryAxis (b d)
open Row314SmallerTransfers (Meets)
set_option maxRecDepth 48000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 2048
structure Row where
  start : ℕ
  period : ℕ
  first : ℕ
  step : ℕ
  bi : ℕ
  ei : ℕ
  bu : ℕ
  eu : ℕ
  lowerDonor : Bool

def row : Fin 18 → Row
  | 0 => ⟨991939,1594323,381514257157622304585964219800446345266,613199874399246073274194555488234897408,0,35,0,35,true⟩
  | 1 => ⟨3594506,4782969,230416579380917430229780805029078802482,306599937199623036637097277744117448704,0,34,21,55,true⟩
  | 2 => ⟨1929021,4782969,989239545325178711674975953430543376434,2452799497596984293096778221952939589632,0,37,3,40,true⟩
  | 3 => ⟨110981,4782969,170739856511637461906829031735984698418,7358398492790952879290334665858818768896,0,37,1,38,true⟩
  | 4 => ⟨7695235,14348907,986566548993999432467369849110661197618,1839599623197738219822583666464704692224,2,37,29,64,true⟩
  | 5 => ⟨14274044,14348907,2745002760661393623368650552374885512242,2759399434796607329733875499697057038336,0,34,0,34,true⟩
  | 6 => ⟨35654307,43046721,1928414030702146220714602916181064024882,2328243273109637434462957452869391876096,4,33,29,58,true⟩
  | 7 => ⟨2272139,43046721,6991182761436555521158671625465832493874,132451172870237151827226023985458737840128,0,38,21,59,false⟩
  | 8 => ⟨31172956,43046721,2997393374594706090012205772183987770162,4139099152194910994600813249545585557504,0,33,21,54,true⟩
  | 9 => ⟨13576890,129140163,979100611301981091811291878836400030514,9312973092438549737851829811477567504384,4,35,29,60,true⟩
  | 10 => ⟨47073077,129140163,144839935138807567922036773643016712049458,397353518610711455481678071956376213520384,0,38,21,59,false⟩
  | 11 => ⟨65574148,129140163,134510792446248917648055859269029559501874,264902345740474303654452047970917475680256,0,39,21,60,false⟩
  | 12 => ⟨25536245,129140163,6547741501745452942410733294003002626866,33112793217559287956806505996364684460032,0,36,21,57,true⟩
  | 13 => ⟨346174996,387420489,710101074549007898428099815353986049868850,794707037221422910963356143912752427040768,0,39,21,60,false⟩
  | 14 => ⟨56373437,1162261467,173456367738062660949165595474379919180850,3576181667496403099335102647607385921683456,0,38,21,59,false⟩
  | 15 => ⟨407241104,1162261467,104420578058445666598585423592520253178674,298015138958033591611258553967282160140288,0,36,0,36,true⟩
  | 16 => ⟨562623893,1162261467,288524471395417750042141167302421317354290,596030277916067183222517107934564320280576,0,37,21,58,true⟩
  | _ => ⟨679787825,1162261467,1394433654888214472326932405246423221338930,2384121111664268732890068431738257281122304,0,39,1,40,false⟩

def index (i : Fin 18) (u : ℕ) := (row i).start+(row i).period*u
def helper (i : Fin 18) (u : ℕ) := (row i).first+(row i).step*u
private def stride := 17846465180606059534306246656

private def Matches (i j a m c s : ℕ) : Prop :=
  2^i*(m/2^i)=m ∧ 2^j*(s/2^j)=s ∧ shortcutStep^[i] a=shortcutStep^[j] c ∧
  shortcutSlope i a*(m/2^i)=shortcutSlope j c*(s/2^j)
private instance (i j a m c s : ℕ) : Decidable (Matches i j a m c s) := by unfold Matches;infer_instance

private theorem lift {i j a m c s : ℕ} (ok : Matches i j a m c s) (u : ℕ) :
    shortcutStep^[i] (a+m*u)=shortcutStep^[j] (c+s*u) := by
  obtain ⟨l,r,e,w⟩:=ok
  rw [show m*u=2^i*((m/2^i)*u) by rw [←Nat.mul_assoc,l],
    show s*u=2^j*((s/2^j)*u) by rw [←Nat.mul_assoc,r],shortcutIterate_add_pow,shortcutIterate_add_pow,
    e,←Nat.mul_assoc,←Nat.mul_assoc,w]

private theorem lower_test (i : Fin 18) :
    Matches (row i).bi (row i).ei (b (row i).start) (stride*(row i).period) (row i).first (row i).step := by
  revert i;decide +kernel
private theorem upper_test (i : Fin 18) :
    Matches (row i).bu (row i).eu (9*b (row i).start-1) (9*(stride*(row i).period))
      (9*(row i).first-1) (9*(row i).step) := by revert i;decide +kernel

private theorem original (i : Fin 18) (u : ℕ) :
    b (index i u)=b (row i).start+(stride*(row i).period)*u := by unfold b index stride;ring
private theorem upper_affine (a m u : ℕ) (pos : 0<a) :
    9*(a+m*u)-1=(9*a-1)+(9*m)*u := by simp only [Nat.mul_add,Nat.mul_assoc];omega
private theorem positive (i : Fin 18) : 0<(row i).first := by revert i;decide +kernel

theorem contacts (i : Fin 18) (u : ℕ) :
    shortcutStep^[(row i).bi] (b (index i u))=shortcutStep^[(row i).ei] (helper i u) ∧
    shortcutStep^[(row i).bu] (9*b (index i u)-1)=shortcutStep^[(row i).eu] (9*helper i u-1) := by
  rw [original]
  refine ⟨lift (lower_test i) u,?_⟩
  unfold helper
  rw [upper_affine _ _ _ (by unfold b;omega),upper_affine _ _ _ (positive i)]
  exact lift (upper_test i) u

theorem meet (i : Fin 18) (u : ℕ) : Meets (b (index i u)) (helper i u) ∧
    Meets (9*b (index i u)-1) (9*helper i u-1) :=
  ⟨⟨_,_,(contacts i u).1⟩,⟨_,_,(contacts i u).2⟩⟩

theorem bounds (i : Fin 18) (u : ℕ) : 0<helper i u ∧ helper i u%2304=2098 ∧
    ¬Row314OwnThreeFourFive.Raised (helper i u) ∧ helper i u<2^30*b (index i u) ∧
    ((row i).lowerDonor=true → helper i u<2^30*d (index i u)) := by
  unfold Row314OwnThreeFourFive.Raised b d
  fin_cases i <;> simp [helper,index,row] <;> omega

theorem interior (i : Fin 18) (u : ℕ) : Row314JointInterior.Donors (helper i u) := by
  fin_cases i
  · refine ⟨Row314JointInterior.b41472_34660, .b41472_34660Path, Row314JointInterior.b41472_34660[21]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (381514257157622304585964219800446345266+613199874399246073274194555488234897408*u)%61917364224=175582257202%61917364224
    omega
  · refine ⟨Row314JointInterior.b41472_31204, .b41472_31204Path, Row314JointInterior.b41472_31204[16]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (230416579380917430229780805029078802482+306599937199623036637097277744117448704*u)%61917364224=170422476850%61917364224
    omega
  · refine ⟨Row314JointInterior.b41472_34660, .b41472_34660Path, Row314JointInterior.b41472_34660[21]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (989239545325178711674975953430543376434+2452799497596984293096778221952939589632*u)%61917364224=175582257202%61917364224
    omega
  · refine ⟨Row314JointInterior.b124416_103090, .b124416_103090Path, Row314JointInterior.b124416_103090[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (170739856511637461906829031735984698418+7358398492790952879290334665858818768896*u)%1486016741376=4203337266226%1486016741376
    omega
  · refine ⟨Row314JointInterior.b41472_34660, .b41472_34660Path, Row314JointInterior.b41472_34660[10]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (986566548993999432467369849110661197618+1839599623197738219822583666464704692224*u)%2972033482752=8427948502834%2972033482752
    omega
  · refine ⟨Row314JointInterior.b124416_49842, .b124416_49842Path, Row314JointInterior.b124416_49842[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (2745002760661393623368650552374885512242+2759399434796607329733875499697057038336*u)%1141260857376768=2739722140415026%1141260857376768
    omega
  · refine ⟨Row314JointInterior.b41472_34660, .b41472_34660Path, Row314JointInterior.b41472_34660[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (1928414030702146220714602916181064024882+2328243273109637434462957452869391876096*u)%940369969152=2666655580978%940369969152
    omega
  · refine ⟨Row314JointInterior.b124416_103090, .b124416_103090Path, Row314JointInterior.b124416_103090[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (6991182761436555521158671625465832493874+132451172870237151827226023985458737840128*u)%208971104256=591094305586%208971104256
    omega
  · refine ⟨Row314JointInterior.b124416_103090, .b124416_103090Path, Row314JointInterior.b124416_103090[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (2997393374594706090012205772183987770162+4139099152194910994600813249545585557504*u)%208971104256=591094305586%208971104256
    omega
  · refine ⟨Row314JointInterior.b41472_34660, .b41472_34660Path, Row314JointInterior.b41472_34660[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (979100611301981091811291878836400030514+9312973092438549737851829811477567504384*u)%940369969152=2666655580978%940369969152
    omega
  · refine ⟨Row314JointInterior.b124416_49842, .b124416_49842Path, Row314JointInterior.b124416_49842[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (144839935138807567922036773643016712049458+397353518610711455481678071956376213520384*u)%320979616137216=770546851992370%320979616137216
    omega
  · refine ⟨Row314JointInterior.b41472_35506, .b41472_35506Path, Row314JointInterior.b41472_35506[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (134510792446248917648055859269029559501874+264902345740474303654452047970917475680256*u)%26748301344768=76397181633586%26748301344768
    omega
  · refine ⟨Row314JointInterior.b124416_103090, .b124416_103090Path, Row314JointInterior.b124416_103090[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (6547741501745452942410733294003002626866+33112793217559287956806505996364684460032*u)%208971104256=591094305586%208971104256
    omega
  · refine ⟨Row314JointInterior.b124416_79026, .b124416_79026Path, Row314JointInterior.b124416_79026[13]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (710101074549007898428099815353986049868850+794707037221422910963356143912752427040768*u)%80244904034304=211459592127538%80244904034304
    omega
  · refine ⟨Row314JointInterior.b13824_11442, .b13824_11442Path, Row314JointInterior.b13824_11442[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (173456367738062660949165595474379919180850+3576181667496403099335102647607385921683456*u)%1444408272617472=4084369924932658%1444408272617472
    omega
  · refine ⟨Row314JointInterior.b41472_34660, .b41472_34660Path, Row314JointInterior.b41472_34660[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (104420578058445666598585423592520253178674+298015138958033591611258553967282160140288*u)%940369969152=2666655580978%940369969152
    omega
  · refine ⟨Row314JointInterior.b41472_34660, .b41472_34660Path, Row314JointInterior.b41472_34660[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (288524471395417750042141167302421317354290+596030277916067183222517107934564320280576*u)%940369969152=2666655580978%940369969152
    omega
  · refine ⟨Row314JointInterior.b41472_34660, .b41472_34660Path, Row314JointInterior.b41472_34660[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (1394433654888214472326932405246423221338930+2384121111664268732890068431738257281122304*u)%940369969152=2666655580978%940369969152
    omega

#print axioms contacts
#print axioms bounds
#print axioms interior
end CollatzConjecture.FifthDirectInteriorBook
