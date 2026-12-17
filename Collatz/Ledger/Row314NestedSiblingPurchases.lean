import Collatz.Ledger.Row314NestedSiblingRule
import Collatz.Ledger.Row314UniqueSelectedOwner
import Collatz.Ledger.Row314BatchTwoDonorCatalogue

namespace CollatzConjecture.Row314NestedSiblingPurchases
open AffineHelperChain (Chain)
open Row314EnvelopePaths (Claim)
open Row314RecursiveTerminalRays (Ray)
open Row314NestedSiblingRule (Owner Certificate Sourced price)
open Row314CommonRank (Below Guard Paid parent)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 4096

def owner3484 : Claim := ⟨⟨1255474,1492992⟩,60002249473291454328663620722092177946404129893004⟩
def circuit3484 : Chain := ⟨⟨460135862761352914,547187354725515264⟩,51,[
  ⟨⟨153378620920451026,182395784908505088⟩,false,51,51⟩,
  ⟨⟨291179725653668626,346266997912240128⟩,false,44,44⟩],51⟩
theorem certified3484 : Certificate circuit3484 3484 owner3484 := by
  refine ⟨by decide +kernel,by decide +kernel,(Ray.via (i:=3484) (j:=90) (a:=247994) (s:=294912) (by decide +kernel) (.leaf (by decide +kernel) : Ray 90 ⟨1379092328146,1855425871872⟩) : Ray 3484 ⟨460135862761352914,547187354725515264⟩),by decide +kernel,?_⟩
  intro g mem
  simp only [circuit3484,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact ⟨(Ray.via (i:=3484) (j:=90) (a:=247994) (s:=294912) (by decide +kernel) (.leaf (by decide +kernel) : Ray 90 ⟨459697442770,618475290624⟩) : Ray 3484 ⟨153378620920451026,182395784908505088⟩),by decide +kernel⟩
  · exact ⟨(Ray.via (i:=3484) (j:=90) (a:=247994) (s:=294912) (by decide +kernel) (.leaf (by decide +kernel) : Ray 90 ⟨872706863890,1174136684544⟩) : Ray 3484 ⟨291179725653668626,346266997912240128⟩),by decide +kernel⟩

/-- The frozen public selector chooses this owner at every parameter of this cylinder. -/
theorem selected3484 (t : ℕ) :
    Row314CompFiveLocate.pick (544+648*t) = some ⟨3484,owner3484,1*t⟩ := by
  apply Row314UniqueSelectedOwner.pick_exact (f:=⟨1255474,1492992⟩) (z:=t)
  · decide +kernel
  · rfl
  · decide
  · change 1255474+1492992*(1*t)=2098+2304*(544+648*t)
    omega
  · change 1255474+1492992*t=1255474+1492992*(1*t)
    omega

def owner3502 : Claim := ⟨⟨1421362,2239488⟩,1559557990044533409457190012031243⟩
def circuit3502 : Chain := ⟨⟨194437884514605082346386,306354878664883681886208⟩,59,[
  ⟨⟨8534996302424365754578,13447676429734263128064⟩,true,64,64⟩,
  ⟨⟨133359317225380715410,210119944214597861376⟩,true,58,58⟩,
  ⟨⟨266718634450761432466,420239888429195722752⟩,false,59,59⟩,
  ⟨⟨123620277731962258,194775186325635072⟩,true,40,40⟩,
  ⟨⟨112521923908915280338,177288702931066945536⟩,true,53,53⟩,
  ⟨⟨76814966721819291788242,121029087867608368152576⟩,false,64,64⟩,
  ⟨⟨6401247226818274315666,10085757322300697346048⟩,true,62,62⟩],59⟩
theorem certified3502 : Certificate circuit3502 3502 owner3502 := by
  refine ⟨by decide +kernel,by decide +kernel,(Ray.via (i:=3502) (j:=119) (a:=13800060296) (s:=21743271936) (by decide +kernel) (.leaf (by decide +kernel) : Ray 119 ⟨5172307166098,14089640214528⟩) : Ray 3502 ⟨194437884514605082346386,306354878664883681886208⟩),by decide +kernel,?_⟩
  intro g mem
  simp only [circuit3502,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(Ray.via (i:=3502) (j:=119) (a:=13800060296) (s:=21743271936) (by decide +kernel) (.leaf (by decide +kernel) : Ray 119 ⟨227042289874,618475290624⟩) : Ray 3502 ⟨8534996302424365754578,13447676429734263128064⟩),by decide +kernel⟩
  · exact ⟨(Ray.via (i:=3502) (j:=119) (a:=13800060296) (s:=21743271936) (by decide +kernel) (.leaf (by decide +kernel) : Ray 119 ⟨3547536274,9663676416⟩) : Ray 3502 ⟨133359317225380715410,210119944214597861376⟩),by decide +kernel⟩
  · exact ⟨(Ray.via (i:=3502) (j:=119) (a:=13800060296) (s:=21743271936) (by decide +kernel) (.leaf (by decide +kernel) : Ray 119 ⟨7095074194,19327352832⟩) : Ray 3502 ⟨266718634450761432466,420239888429195722752⟩),by decide +kernel⟩
  · exact ⟨(Ray.via (i:=3502) (j:=119) (a:=13800060296) (s:=21743271936) (by decide +kernel) (.leaf (by decide +kernel) : Ray 119 ⟨3288466,8957952⟩) : Ray 3502 ⟨123620277731962258,194775186325635072⟩),by decide +kernel⟩
  · exact ⟨(Ray.via (i:=3502) (j:=37) (a:=3881266958) (s:=6115295232) (by decide +kernel) (.leaf (by decide +kernel) : Ray 37 ⟨10241292754,28991029248⟩) : Ray 3502 ⟨112521923908915280338,177288702931066945536⟩),by decide +kernel⟩
  · exact ⟨(Ray.via (i:=3502) (j:=119) (a:=13800060296) (s:=21743271936) (by decide +kernel) (.leaf (by decide +kernel) : Ray 119 ⟨2043380605906,5566277615616⟩) : Ray 3502 ⟨76814966721819291788242,121029087867608368152576⟩),by decide +kernel⟩
  · exact ⟨(Ray.via (i:=3502) (j:=119) (a:=13800060296) (s:=21743271936) (by decide +kernel) (.leaf (by decide +kernel) : Ray 119 ⟨170281717138,463856467968⟩) : Ray 3502 ⟨6401247226818274315666,10085757322300697346048⟩),by decide +kernel⟩

/-- The frozen public selector chooses this owner at every parameter of this cylinder. -/
theorem selected3502 (t : ℕ) :
    Row314CompFiveLocate.pick (616+1944*t) = some ⟨3502,owner3502,2*t⟩ := by
  apply Row314UniqueSelectedOwner.pick_exact (f:=⟨1421362,4478976⟩) (z:=t)
  · decide +kernel
  · rfl
  · decide
  · change 1421362+2239488*(2*t)=2098+2304*(616+1944*t)
    omega
  · change 1421362+4478976*t=1421362+2239488*(2*t)
    omega


def Cut (extra : ℕ → Prop) (b : ℕ) : Prop :=
  Sourced extra circuit3484 3484 owner3484 b ∨ Sourced extra circuit3502 3502 owner3502 b

theorem cut_pay {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (hit : Cut extra b) (below : Below (price extra) P b) :
    Q P b := by
  rcases hit with first | second
  · exact Row314NestedSiblingRule.pay inc inv certified3484 first below
  · exact Row314NestedSiblingRule.pay inc inv certified3502 second below

def SuccessorRemaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Cut Extra (parent h) →
    Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h)

theorem successor_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔ SuccessorRemaining P := by
  constructor
  · intro prior h g cb old seed _ below
    exact prior h g cb old seed below
  · intro next h g cb old seed below
    by_cases ready : Cut Extra (parent h)
    · exact cut_pay (fun _ m => Or.inl m) inv ready below
    exact next h g cb old seed ready below

theorem successor_open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ SuccessorRemaining ReachesOne :=
  Row314CrossedFloorBatchCriterion.open_steps_iff.trans (successor_iff invariant)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Row314BatchPointed.Callback h → ¬Paid Row314BatchPointed.weight h →
    ¬Row314BatchSeedCriterion.Covered h → ¬Row314Cell28ThreeGates.Whole h →
    ¬Row314TwoDonorCuts.Cut h → ¬Row314BatchSiblingCircuits.Cut (parent h) →
    ¬Row314BatchShieldCrossed.Cut h → ¬Cut Row314BatchPointed.Extra (parent h) →
    Below Row314BatchPointed.weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314BatchTwoDonorCatalogue.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h g cb paid seed whole cat sibling cross _ below
    exact prior h g cb paid seed whole cat sibling cross below
  · intro next h g cb paid seed whole cat sibling cross below
    by_cases ready : Cut Row314BatchPointed.Extra (parent h)
    · exact cut_pay (fun _ p => p) inv ready below
    exact next h g cb paid seed whole cat sibling cross ready below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchTwoDonorCatalogue.open_steps_iff.trans (remaining_iff invariant)

#print axioms certified3484
#print axioms certified3502
#print axioms selected3484
#print axioms selected3502
#print axioms cut_pay
#print axioms successor_open_steps_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314NestedSiblingPurchases
