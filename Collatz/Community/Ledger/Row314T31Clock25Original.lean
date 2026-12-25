import Collatz.Community.Ledger.Row314BoardM331ExactPrice
import Collatz.Community.Ledger.Row314M331MiddleDonor
import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314T31Clock25Original

open Row314CommonRank (Paid)
open Row314M331MiddleDonor (issuer owner stock parent_issuer owner_budget)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open Row314BoardPrefixRepresentatives (buyer markedIndex)

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive Book where
  | lower | upperMinus | upperPlus
  deriving DecidableEq

private def header : Book → ℕ × ℕ
  | .lower => (1277989426, 1207959552)
  | .upperMinus => (1579979314, 1207959552)
  | .upperPlus => (1420330314034, 695784701952)

private theorem wallet (b : Book) (x : ℕ) (live : x%2304=2098)
    (small : ¬Row314OwnThreeFourFive.Raised x)
    (onSlot : x%(header b).2 = (header b).1%(header b).2) : stock x = x := by
  apply Row314Shared54Coupons.priced live small
  apply Or.inl
  apply Or.inr
  apply Or.inl
  cases b with
  | lower =>
    refine ⟨Row314JointInterior.b41472_2404, .b41472_2404Path,
      Row314JointInterior.b41472_2404[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change x%1207959552=1277989426%1207959552
    exact onSlot
  | upperMinus =>
    refine ⟨Row314JointInterior.b41472_12772, .b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change x%1207959552=1579979314%1207959552
    exact onSlot
  | upperPlus =>
    refine ⟨Row314JointInterior.b41472_1714, .b41472_1714Path,
      Row314JointInterior.b41472_1714[9]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change x%695784701952=1420330314034%695784701952
    exact onSlot

structure Ticket where
  first : ℕ
  step : ℕ
  donor : ℕ
  donorStep : ℕ
  book : Book
  sourceLowerClock : ℕ
  donorLowerClock : ℕ
  lowerValue : ℕ
  lowerStep : ℕ
  sourceUpperClock : ℕ
  donorUpperClock : ℕ
  upperValue : ℕ
  upperStep : ℕ

def ticket (i : Fin 13) : Ticket :=
  match i.val with
  | 0 => ⟨5173634680, 8153726976, 14138772575479315442776707634, 22282920707136844948184236032, .lower,
          49, 91, 95236793289135146, 150094635296999121, 24, 66, 1461187244772904230548, 2302853330424305811456⟩
  | 1 => ⟨126981365195, 220150628352, 1606579386758622591811621426, 2785365088392105618523029504, .upperMinus,
          24, 63, 147585547793937916250, 255872592269367312384, 49, 88, 568009069518847254401, 984770902183611232881⟩
  | 2 => ⟨2390857243, 8153726976, 6533856546674514683014976050, 22282920707136844948184236032, .lower,
          49, 91, 4890127028704400, 16677181699666569, 24, 66, 675248703111209051351, 2302853330424305811456⟩
  | 3 => ⟨3226048243, 8153726976, 8816309084402744923565888050, 22282920707136844948184236032, .lower,
          49, 91, 6598380457096631, 16677181699666569, 24, 66, 911131310114311922351, 2302853330424305811456⟩
  | 4 => ⟨547386699579, 660451885056, 42550791823267318009811098446130, 51339849309243290760616479817728, .upperPlus,
          24, 74, 636206468469711297578, 767617776808101937152, 49, 99, 22036977510407444768762, 26588814358957503287787⟩
  | 5 => ⟨477156318720, 660451885056, 37091473359930503481283089836338, 51339849309243290760616479817728, .upperPlus,
          24, 74, 554580402984561237425, 767617776808101937152, 49, 99, 6403202143731587351945, 8862938119652501095929⟩
  | 6 => ⟨4761337552, 8153726976, 13012025967695394192784921138, 22282920707136844948184236032, .lower,
          49, 91, 29215728610639418, 50031545098999707, 24, 66, 1344742358019416703980, 2302853330424305811456⟩
  | 7 => ⟨79641777147, 660451885056, 6190907967706184557175780190514, 51339849309243290760616479817728, .upperPlus,
          24, 74, 92564568742093769834, 767617776808101937152, 49, 99, 3206259949755914496677, 26588814358957503287787⟩
  | 8 => ⟨644670478203, 660451885056, 50113090679249014359088840616242, 51339849309243290760616479817728, .upperPlus,
          24, 74, 749275655728544778986, 767617776808101937152, 49, 99, 77860434903005845123274, 79766443076872509863361⟩
  | 9 => ⟨5267547619, 8153726976, 14395422642285670498277560882, 22282920707136844948184236032, .lower,
          49, 91, 10773950246656868, 16677181699666569, 24, 66, 1487711032604242658207, 2302853330424305811456⟩
  | 10 => ⟨1568117806, 8153726976, 4285432275017198683300860466, 22282920707136844948184236032, .lower,
          49, 91, 28866072040667588, 150094635296999121, 24, 66, 442882785274660150154, 2302853330424305811456⟩
  | 11 => ⟨157607458908, 660451885056, 12251525619759314051463832447282, 51339849309243290760616479817728, .upperPlus,
          24, 74, 183181076401288773221, 767617776808101937152, 49, 99, 6345042782568960495359, 26588814358957503287787⟩
  | _ => ⟨1885098184, 8153726976, 5151692409736267354923110962, 22282920707136844948184236032, .lower,
          49, 91, 11567026357157144, 50031545098999707, 24, 66, 532407406506772319972, 2302853330424305811456⟩

def parameter (i : Fin 13) (n : ℕ) : ℕ := (ticket i).first + (ticket i).step*n

private abbrev slope (t : Ticket) := 36691771392*t.step

private def Good (t : Ticket) : Prop :=
  0<t.donor ∧ t.donor%9=1 ∧ t.donorStep%9=0 ∧
  t.donor<2^65*owner t.first ∧ t.donorStep≤2^65*slope t ∧
  t.donor%2304=2098 ∧ t.donorStep%2304=0 ∧
  t.donor%2304≠1522 ∧ t.donor%4608≠370 ∧ t.donor%9216≠2674 ∧ t.donor%9437184≠6010930 ∧
  t.donorStep%4608=0 ∧ t.donorStep%9216=0 ∧ t.donorStep%9437184=0 ∧
  t.donor%(header t.book).2=(header t.book).1%(header t.book).2 ∧
  t.donorStep%(header t.book).2=0 ∧
  replay t.sourceLowerClock (owner t.first) (slope t) = some (t.lowerValue,t.lowerStep) ∧
  replay t.donorLowerClock t.donor t.donorStep = some (t.lowerValue,t.lowerStep) ∧
  replay t.sourceUpperClock (9*owner t.first-1) (9*slope t) = some (t.upperValue,t.upperStep) ∧
  replay t.donorUpperClock (9*t.donor-1) (9*t.donorStep) = some (t.upperValue,t.upperStep)

private instance (t : Ticket) : Decidable (Good t) := by unfold Good; infer_instance

private theorem checked : ∀ i : Fin 13, Good (ticket i) := by decide +kernel

private theorem fixed_mod (a d n q : ℕ) (h : d%q=0) : (a+d*n)%q = a%q := by
  rw [Nat.add_mod, Nat.mul_mod, h]
  simp

private theorem upper_affine (a d n : ℕ) (positive : 0<a) :
    9*(a+d*n)-1 = (9*a-1)+(9*d)*n := by
  rw [Nat.mul_add, ←Nat.mul_assoc]
  omega

private theorem purchase (t : Ticket) (n : ℕ) (good : Good t) :
    Paid stock (issuer (t.first+t.step*n)) := by
  obtain ⟨dpos,one,m9,firstMargin,stepMargin,own,m2304,f2304,f4608,f9216,f9437184,
    m4608,m9216,m9437184,onSlot,slotStep,sl,dl,su,du⟩ := good
  have unstressed : ¬Row314OwnThreeFourFive.Raised (t.donor+t.donorStep*n) := by
    unfold Row314OwnThreeFourFive.Raised
    rw [fixed_mod _ _ _ _ m2304, fixed_mod _ _ _ _ m4608,
      fixed_mod _ _ _ _ m9216, fixed_mod _ _ _ _ m9437184]
    tauto
  have fee := wallet t.book (t.donor+t.donorStep*n)
    ((fixed_mod _ _ _ _ m2304).trans own) unstressed ((fixed_mod _ _ _ _ slotStep).trans onSlot)
  have origin : owner (t.first+t.step*n) = owner t.first+slope t*n := by
    simp only [owner, slope, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have sourcePos : 0<owner t.first := by unfold owner; omega
  have strict : stock (t.donor+t.donorStep*n) < stock (owner (t.first+t.step*n)) := by
    rw [fee]
    apply Nat.lt_of_lt_of_le _ (owner_budget _)
    rw [origin, Nat.mul_add, ←Nat.mul_assoc]
    have rate := Nat.mul_le_mul_right n stepMargin
    omega
  apply Or.inr
  apply Or.inr
  apply Or.inl
  rw [parent_issuer]
  refine ⟨t.donor+t.donorStep*n, by omega, (fixed_mod _ _ _ _ m9).trans one, strict,
    ⟨t.sourceLowerClock,t.donorLowerClock,?_⟩, ⟨t.sourceUpperClock,t.donorUpperClock,?_⟩⟩
  · rw [origin]
    exact (replay_sound _ _ _ _ _ sl n).trans (replay_sound _ _ _ _ _ dl n).symm
  · rw [origin, upper_affine _ _ _ sourcePos, upper_affine _ _ _ dpos]
    exact (replay_sound _ _ _ _ _ su n).trans (replay_sound _ _ _ _ _ du n).symm

/-- Every row and every natural lift pays the original issuer at strictly smaller stock. -/
theorem paid (i : Fin 13) (n : ℕ) : Paid stock (issuer (parameter i n)) :=
  purchase (ticket i) n (checked i)

/-- The selected original buyer comparison at its own Below threshold, for every invariant predicate. -/
theorem original (i : Fin 13) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (buyer (markedIndex (parameter i n)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (parameter i n))) :=
  Row314BoardM331ExactPrice.physical inv (parameter i n) (Or.inl (paid i n)) below

#print axioms paid
#print axioms original

end CollatzConjecture.Row314T31Clock25Original
