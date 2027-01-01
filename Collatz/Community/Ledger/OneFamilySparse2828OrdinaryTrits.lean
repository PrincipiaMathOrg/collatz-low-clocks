import Collatz.Community.Ledger.OneFamilySparse2828EarlierBuyer
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse2828OrdinaryTrits
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse2828EarlierBuyer (buyer wallet)
open private coeff contact from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Grant where
  start : ℕ
  trits : ℕ
  input : ℕ
  increment : ℕ
  lowerClock : ℕ
  inputClock : ℕ

def stride (g : Grant) := 3^(8+g.trits)
def buyerStep (g : Grant) := 182395784908505088 * stride g
def good (g : Grant) : Bool := decide (
  0 < g.input ∧ 196609*g.input < buyer g.start ∧ 196609*g.increment ≤ buyerStep g ∧
  2^g.lowerClock ∣ buyerStep g ∧ 2^g.inputClock ∣ g.increment ∧
  coeff (buyer g.start) (buyerStep g) g.lowerClock = coeff g.input g.increment g.inputClock)

theorem address (g : Grant) (j : ℕ) :
    buyer (g.start+stride g*j) = buyer g.start + buyerStep g*j := by
  unfold buyer buyerStep
  ring

theorem purchase (g : Grant) (ok : good g=true) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (g.start+stride g*j))) :
    Q P (buyer (g.start+stride g*j)) := by
  obtain ⟨hp,hs,hv,bd,ad,hc⟩ := of_decide_eq_true ok
  let t := g.start+stride g*j
  have floor : buyer t ≤ V (buyer t) := by unfold V rank; split <;> omega
  have affordable (a : ℕ) (pos : 0 < a) (price : 196609*a ≤ buyer t) : P a ↔ P 1 :=
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (price.trans floor)
  have eqn : shortcutStep^[g.lowerClock] (buyer t) =
      shortcutStep^[g.inputClock] (g.input+g.increment*j) := by
    rw [show buyer t=buyer g.start+buyerStep g*j from address _ _]
    exact contact bd ad hc j
  have cost : 196609*(g.input+g.increment*j) < buyer t := by
    rw [show buyer t=buyer g.start+buyerStep g*j from address _ _, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le hs (Nat.mul_le_mul_right j hv)
  have low := (move inv eqn).trans (affordable _ (by omega) cost.le)
  obtain ⟨_,_,upper⟩ := OneFamilySparse2828EarlierBuyer.paths t
  have hi := (move inv upper).trans (affordable (wallet t-1)
    (by unfold wallet; omega) (by unfold wallet buyer; omega))
  exact low.trans hi.symm

def grants : List Grant := [
  ⟨3839008417004535,25,3419615363901816128363560959,4951760157141521099596496896,26,67⟩,
  ⟨18412841364768537,27,14578957986512562344190541823,39614081257132168796771975168,26,70⟩,
  ⟨40281738797757408,27,31894359263848502719157073135,39614081257132168796771975168,26,70⟩,
  ⟨18281566074736023,27,14475016563234279976228356095,39614081257132168796771975168,26,70⟩,
  ⟨40507954396125486,27,32073472722720333224936849407,39614081257132168796771975168,26,70⟩,
  ⟨17519330305071213,27,13871491933786084816647646847,39614081257132168796771975168,26,70⟩,
  ⟨8045705920809669,27,6370445835467830851769729023,39614081257132168796771975168,26,70⟩,
  ⟨36620966036712813,27,28995824962479983639908057087,39614081257132168796771975168,26,70⟩,
  ⟨1568463230054949,27,1241881091644779152284774399,39614081257132168796771975168,26,70⟩,
  ⟨20872891647677805,27,16526781736727846366247550975,39614081257132168796771975168,26,70⟩,
  ⟨30346398245626215,27,24027734573953119183548973055,39614081257132168796771975168,26,70⟩,
  ⟨35477612382215598,27,28090538018307690900536993215,39614081257132168796771975168,26,70⟩,
  ⟨36479107518577224,27,28883503928753764898704353791,39614081257132168796771975168,26,70⟩,
  ⟨21033661723380906,27,16654076602997032711484080127,39614081257132168796771975168,26,70⟩,
  ⟨14098520880678291,27,11162956304216370338655633407,39614081257132168796771975168,26,70⟩,
  ⟨11551311769691202,27,9146121755095732403992684543,39614081257132168796771975168,26,70⟩,
  ⟨37342980131891640,27,29567502790510536663700078591,39614081257132168796771975168,26,70⟩,
  ⟨41244393265181223,27,32656571828333758555127021567,39614081257132168796771975168,26,70⟩,
  ⟨4686669194048394,27,3710820721426073654117007359,39614081257132168796771975168,26,70⟩,
  ⟨37399262948432322,27,29612066516524015627985025183,39614081257132168796771975168,26,70⟩,
  ⟨39409662832751301,27,31203865135158590064956538879,39614081257132168796771975168,26,70⟩,
  ⟨36817878971761584,27,29151737097397407191851335679,39614081257132168796771975168,26,70⟩,
  ⟨38901505652974761,27,30801515382193126625236066047,39614081257132168796771975168,26,70⟩,
  ⟨44605452571745037,27,35317798384835233355915145063,39614081257132168796771975168,26,70⟩,
  ⟨19463043685028649,27,15410489372738821287888027647,39614081257132168796771975168,26,70⟩,
  ⟨44944775969297154,27,35586468573142979114584809471,39614081257132168796771975168,26,70⟩,
  ⟨15733336960180284,27,12457374393558028344405655551,39614081257132168796771975168,26,70⟩,
  ⟨7782849815379351,27,6162321079399521793788018687,39614081257132168796771975168,26,70⟩,
  ⟨1509812029645728,27,1195442121706077883168562175,39614081257132168796771975168,26,70⟩]

theorem checked : grants.all good = true := by decide +kernel

theorem original (g : Grant) (mem : g ∈ grants) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (g.start+stride g*j))) :
    Q P (buyer (g.start+stride g*j)) := purchase g (List.all_eq_true.mp checked g mem) j inv below

theorem selected_original (g : Grant) (mem : g ∈ grants) (b : ℕ)
    (hit : HeightOneSparseJacobiOriginal.Accepts b (buyer g.start) (2^51*3^(12+g.trits)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨j, hj⟩ := (HeightOneSparseJacobiOriginal.actual_membership b (buyer g.start) 51 (12+g.trits)).mp hit
  have period : buyerStep g=2^51*3^(12+g.trits) := by
    unfold buyerStep stride
    rw [pow_add, pow_add]
    ring
  have atBuyer : b=buyer (g.start+stride g*j) := by rw [address, period]; exact hj
  rw [atBuyer] at below ⊢
  exact original g mem j inv below

#print axioms checked
#print axioms purchase
#print axioms original
#print axioms selected_original
end CollatzConjecture.OneFamilySparse2828OrdinaryTrits
