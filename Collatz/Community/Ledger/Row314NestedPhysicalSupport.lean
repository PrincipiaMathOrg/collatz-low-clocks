import Collatz.Community.Ledger.Row314BatchSiblingCircuits
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314BatchTwoDonorCatalogue

namespace CollatzConjecture.Row314RecursiveTerminalRays
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314BatchSiblingCircuits (Listed)
open private listed_used from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000

def edgeOK (n : Node) (d : Claim) (a s : ℕ) (e : Edge) : Bool :=
  match e.prior with
  | none => false
  | some k => match (n.claims header)[k]? with
    | none => false
    | some dst => decide (dst.form=d.form ∧ dst.fee=d.fee ∧
        offset d.form e.gate.form=a ∧ stride d.form e.gate.form=s)

/-- Each reference must name the actual child claim and the exact rebase of its edge. -/
def reference (i j a s : ℕ) : Bool :=
  match book.get i, header j with
  | some n, some d => n.deps.contains j && n.edges.any (edgeOK n d a s)
  | _, _ => false

theorem follow {i j a s u c : ℕ} (ref : reference i j a s = true) (used : Used j (a+s*u) c) :
    Used i u c := by
  cases node : book.get i with
  | none => simp [reference,node] at ref
  | some n =>
    cases hdr : header j with
    | none => simp [reference,node,hdr] at ref
    | some d =>
      simp only [reference,node,hdr,Bool.and_eq_true_iff] at ref
      obtain ⟨members,found⟩ := ref
      have mem : j ∈ n.deps := by simpa using members
      obtain ⟨e,edge,test⟩ := List.any_eq_true.mp found
      cases idx : e.prior with
      | none => simp [edgeOK,idx] at test
      | some k =>
        cases row : (n.claims header)[k]? with
        | none => simp [edgeOK,idx,row] at test
        | some dst =>
          have cert : dst.form=d.form ∧ dst.fee=d.fee ∧ offset d.form e.gate.form=a ∧
              stride d.form e.gate.form=s := by simpa [edgeOK,idx,row] using test
          obtain ⟨form,fee,off,scale⟩ := cert
          have eq : dst=d := by cases dst; cases d; congr
          subst dst
          exact Row314AffineTerminals.Terminal.via node edge idx row mem hdr
            (by simpa only [off,scale] using used)

def embed (f : Form) (a s : ℕ) : Form := ⟨f.constant+f.slope*a,f.slope*s⟩

inductive Ray : ℕ → Form → Prop where
  | leaf {i f} (found : Listed i f = true) : Ray i f
  | via {i j a s f} (found : reference i j a s=true) (child : Ray j f) : Ray i (embed f a s)

theorem used {i f} (ray : Ray i f) (u : ℕ) : Used i u (value f u) := by
  induction ray generalizing u with
  | leaf found => exact listed_used found u
  | @via i j a s f found _ ih =>
    apply follow found
    have eq : value (embed f a s) u=value f (a+s*u) := by
      simp [value,embed,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [eq]
    exact ih _

#print axioms follow
#print axioms used
end CollatzConjecture.Row314RecursiveTerminalRays

namespace CollatzConjecture.Row314UniqueSelectedOwner
open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314EnvelopePaths (Claim)
open Row314CompFiveData (header header_bound)
open Row314CompFiveLocate (pick)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def separate (i : ℕ) (f : Form) (j : ℕ) : Bool :=
  if j=i then true else match header j with
  | none => true
  | some d => decide (Avoids d.form.constant d.form.slope f.slope (f.constant%f.slope))

/-- A physical cylinder missed by every distinct header has the indicated
selected owner at every parameter. The selector need not be unfolded. -/
theorem pick_exact {i x u z : ℕ} {d : Claim} {f : Form}
    (unique : (List.range 4865).all (separate i f)=true)
    (present : header i=some d) (positive : 0<d.form.slope)
    (target : value d.form u=2098+2304*x) (within : value f z=value d.form u) :
    pick x=some ⟨i,d,u⟩ := by
  obtain ⟨⟨j,c,v⟩,picked,hdr,address,_⟩ := Row314CompFiveLocate.pick_spec x
  change header j=some c at hdr
  change value c.form v=2098+2304*x at address
  have ji : j=i := by
    by_contra ne
    have cert := List.all_eq_true.mp unique j (List.mem_range.mpr (header_bound hdr))
    have apart : Avoids c.form.constant c.form.slope f.slope (f.constant%f.slope) := by
      simpa [separate,ne,hdr] using cert
    apply (avoids_at apart v)
    change value c.form v%f.slope=_
    rw [address,←target,←within]
    simp [value,Nat.add_mod]
  subst j
  rw [present] at hdr
  cases Option.some.inj hdr
  have eq : d.form.slope*v=d.form.slope*u := Nat.add_left_cancel (address.trans target.symm)
  have vu := Nat.eq_of_mul_eq_mul_left positive eq
  simpa only [vu] using picked

#print axioms pick_exact
end CollatzConjecture.Row314UniqueSelectedOwner

namespace CollatzConjecture.Row314NestedSiblingRule
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim)
open AffineHelperChain (Chain)
open Row314CommonRank (Guard Below parent)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BatchSiblingCircuits (Bounds stock)
open Row314RecursiveTerminalRays (Ray)
open Row314OwnTwoLift (OwnOne)
open Row314CompFiveLocate (pick)
open ThreeLowPairRank (Q)
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
set_option exponentiation.threshold 2048

abbrev Base (extra : ℕ → Prop) :=
  Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep extra
noncomputable abbrev Mark (extra : ℕ → Prop) :=
  Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
noncomputable abbrev price (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra

def Owner (extra : ℕ → Prop) (i : ℕ) (d : Claim) (h z : ℕ) : Prop :=
  Guard h ∧ Base extra h ∧ h%8=7 ∧ pick (h/8)=some ⟨i,d,z⟩

def Sourced (extra : ℕ → Prop) (C : Chain) (i : ℕ) (d : Claim) (b : ℕ) : Prop :=
  ∃ h z, Owner extra i d h z ∧ b=value C.caller z

def Certificate (C : Chain) (i : ℕ) (d : Claim) : Prop :=
  C.Valid ∧ C.Small ∧ Ray i C.caller ∧ Bounds d C.caller ∧
    ∀ g∈C.hops, Ray i g.form ∧ Bounds d g.form

theorem mark {extra : ℕ → Prop} (includes : ∀ h, Row314BatchPointed.Extra h → extra h)
    {i : ℕ} {d : Claim} {h z : ℕ} (owner : Owner extra i d h z) {f : Form}
    (terminal : Ray i f) (bounds : Bounds d f) : Mark extra (value f z) := by
  obtain ⟨guard,res,five,selected⟩ := owner
  obtain ⟨contact,chosen,_,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [selected] at chosen
  cases Option.some.inj chosen
  have same : value d.form z=parent h := address.trans (by unfold parent; omega)
  obtain ⟨one,flat,base,sl,bc,bs⟩ := bounds
  have phase : value f z%147456=f.constant%147456 := by
    unfold value; simp [Nat.add_mod,Nat.mul_mod,flat]
  obtain ⟨phaseOne,safe⟩ := one
  have own : OwnOne (value f z) := by constructor <;> omega
  have cap : value f z ≤ d.fee*parent h := by
    rw [←same]; unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add bc (Nat.mul_le_mul_right z bs)
  have large : 2^35*parent h ≤ value f z := by
    rw [←same]; unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right z sl)
  have orig : Row314BatchPointed.Residual h :=
    ⟨res.1,res.2.1,res.2.2.1,res.2.2.2.1,fun p => res.2.2.2.2 (includes h p)⟩
  have expensive : stock (parent h) ≤ stock (value f z) := calc
    _ ≤ 2^65*parent h := Row314BatchSiblingCircuits.fiveUpper guard orig five
    _ = 2^30*(2^35*parent h) := by rw [←Nat.mul_assoc]; rfl
    _ ≤ 2^30*value f z := Nat.mul_le_mul_left _ large
    _ ≤ _ := oneLower _ own.1
  exact ⟨own,h,guard,res,five,⟨⟨i,d,z⟩,selected,Row314RecursiveTerminalRays.used terminal z,cap⟩,expensive⟩

/-- Every helper and the caller itself qualify at the original selected owner.
This applies to arbitrary dependency depth and to paths crossing reference branches. -/
theorem pay {extra P : ℕ → Prop} (includes : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {i b : ℕ} {d : Claim} {C : Chain}
    (cert : Certificate C i d) (source : Sourced extra C i d b)
    (below : Below (price extra) P b) : Q P b := by
  classical
  obtain ⟨h,z,owner,rfl⟩ := source
  obtain ⟨valid,small,caller,cb,helpers⟩ := cert
  have cl : price extra (value C.caller z)=value C.caller z :=
    Row314CostlyTerminalLift.at_discount (mark includes owner caller cb)
  apply C.pay inv valid z _ below
  intro g mem
  obtain ⟨pos,lt,row⟩ := C.small_values small z g mem
  obtain ⟨ray,gd⟩ := helpers g mem
  have gl : price extra (value g.form z)=value g.form z :=
    Row314CostlyTerminalLift.at_discount (mark includes owner ray gd)
  exact ⟨pos,row,gl.trans_lt (lt.trans_eq cl.symm)⟩

#print axioms mark
#print axioms pay
end CollatzConjecture.Row314NestedSiblingRule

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

namespace CollatzConjecture.Row314NestedOriginAudit
open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314CheckedSegments (Segment)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314RecursiveTerminalRays (embed)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

structure Table where
  target : Form
  allowed : Claim → List Form

def Table.pass (T : Table) (d : Claim) (f : Form) : Bool :=
  decide (Avoids f.constant f.slope T.target.slope (T.target.constant%T.target.slope)) ||
    (T.allowed d).any (fun g => decide (f=g))

def Table.edge (T : Table) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => T.pass n.claim e.gate.form
  | some k => match (n.claims header)[k]? with
    | none => true
    | some d => (T.allowed d).all (fun f => T.pass n.claim
        (embed f (offset d.form e.gate.form) (stride d.form e.gate.form)))

def Table.node (T : Table) (n : Node) : Bool := n.edges.all (T.edge n)

private theorem retain {T : Table} {d f} (checked : T.pass d f=true) {u z : ℕ}
    (hit : value f u=value T.target z) : f ∈ T.allowed d := by
  obtain apart|listed := Bool.or_eq_true_iff.mp checked
  · exfalso
    apply (avoids_at (of_decide_eq_true apart) u)
    change value f u%T.target.slope=_
    rw [hit]
    simp [value,Nat.add_mod]
  · obtain ⟨g,mem,eq⟩ := List.any_eq_true.mp listed
    exact (of_decide_eq_true eq) ▸ mem

def Safe (test : Node → Bool) {hdr : Header} {start count : ℕ} (list : Segment hdr start count) : Prop :=
  ∀ i n, list.get i=some n → test n=true

theorem leaf {test : Node → Bool} {hdr : Header} {start : ℕ} {ns : List Node}
    (checked : Row314EnvelopeFootprintBatch.check hdr start ns=true) (ok : ns.all test=true) :
    Safe test (Row314CheckedSegments.ofList checked) := by
  intro i n found
  exact List.all_eq_true.mp ok n (List.mem_of_getElem? found)

theorem join {test : Node → Bool} {hdr : Header} {start a b : ℕ}
    {l : Segment hdr start a} {r : Segment hdr (start+a) b}
    (left : Safe test l) (right : Safe test r) : Safe test (Row314CheckedSegments.append l r) := by
  intro i n found
  change (if i<a then l.get i else r.get (i-a))=some n at found
  split at found
  · exact left _ _ found
  · exact right _ _ found

theorem origins {T : Table} (all : Safe T.node book) {i u c : ℕ} (used : Used i u c) :
    ∀ {d : Claim}, header i=some d → ∀ {z : ℕ}, c=value T.target z →
      ∃ f∈T.allowed d, value f u=c := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro d hdr z hit
    have valid : n.Valid header i := by simpa using book.valid i n found
    have eq := matches_eq valid.1 hdr
    subst d
    have ok := List.all_eq_true.mp (all _ _ found) e mem
    have pass : T.pass n.claim e.gate.form=true := by simpa [Table.edge,bare] using ok
    exact ⟨_,retain pass hit,rfl⟩
  | @via i u n e k dst j c found mem ref dep _ hs _ ih =>
    intro d hdr z hit
    have valid : n.Valid header i := by simpa using book.valid i n found
    have eq := matches_eq valid.1 hdr
    subst d
    obtain ⟨f,listed,source⟩ := ih hs hit
    have ok := List.all_eq_true.mp (all _ _ found) e mem
    simp only [Table.edge,ref,dep] at ok
    have pass := List.all_eq_true.mp ok f listed
    have physical : value (embed f (offset dst.form e.gate.form) (stride dst.form e.gate.form)) u=c := by
      simpa only [embed,value,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using source
    exact ⟨_,retain pass (physical.trans hit),physical⟩

#print axioms origins
end CollatzConjecture.Row314NestedOriginAudit

namespace CollatzConjecture.Row314NestedOriginPurchasing
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim)
open AffineHelperChain (Chain)
open Row314CommonRank (Below parent)
open Row314NestedOriginAudit (Table Safe)
open Row314NestedSiblingRule (Certificate Mark Sourced price)
open Row314CompFiveData (header header_bound)
open Row314CompFiveGraph (book)
open ThreeLowPairRank (Q)
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

structure Purchase where
  index : ℕ
  owner : Claim
  circuit : Chain

def Purchase.matches (r : Purchase) (i : ℕ) (d : Claim) (f : Form) : Bool :=
  decide (r.index=i ∧ r.owner.form=d.form ∧ r.owner.fee=d.fee ∧ r.circuit.caller=f)

def routes (T : Table) (bank : List Purchase) (i : ℕ) : Bool :=
  match header i with
  | none => true
  | some d =>
    decide (d.form.slope%2304=0 ∧ d.form.constant%2304≠2098) ||
    (T.allowed d).all (fun f => bank.any (fun r => r.matches i d f))

/-- Recover a usable source from the actual discount witness. Each possible
height-two header must supply a certified purchase for every retained terminal form. -/
theorem marked_pay {T : Table} {bank : List Purchase} (safe : Safe T.node book)
    (exhaustive : (List.range 4865).all (routes T bank)=true)
    (certs : ∀ r∈bank, Certificate r.circuit r.index r.owner)
    {extra P : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) (marked : Mark extra (value T.target z))
    (below : Below (price extra) P (value T.target z)) : Q P (value T.target z) := by
  obtain ⟨_,h,guard,res,five,⟨⟨i,d,u⟩,chosen,used,_⟩,_⟩ := marked
  obtain ⟨contact,x,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at x
  cases Option.some.inj x
  change header i=some d at hdr
  change value d.form u=2098+2304*(h/8) at addr
  obtain ⟨f,listed,eq⟩ := Row314NestedOriginAudit.origins safe used hdr rfl
  have tested := List.all_eq_true.mp exhaustive i (List.mem_range.mpr (header_bound hdr))
  rw [routes,hdr] at tested
  rcases Bool.or_eq_true_iff.mp tested with off|live
  · obtain ⟨flat,wrong⟩ := of_decide_eq_true off
    have phase := congrArg (· % 2304) addr
    simp [value,Nat.add_mod,Nat.mul_mod,flat] at phase
    exact (wrong phase).elim
  obtain ⟨r,mem,registered⟩ := List.any_eq_true.mp (List.all_eq_true.mp live f listed)
  obtain ⟨idx,form,fee,physical⟩ := of_decide_eq_true registered
  have own : r.owner=d := by
    cases rc:r.owner with
    | mk rf rp =>
      rw [rc] at form fee
      cases d
      congr
  apply Row314NestedSiblingRule.pay inc inv (certs r mem) _ below
  refine ⟨h,u,⟨guard,res,five,?_⟩,?_⟩
  · simpa only [idx,own] using chosen
  · rw [physical]
    exact eq.symm

#print axioms marked_pay
end CollatzConjecture.Row314NestedOriginPurchasing

namespace CollatzConjecture.Row314NestedOriginTables
open Row314NestedOriginAudit (Table Safe leaf join)
open Row314CompFiveData
open Row314EnvelopePaths (Claim)
open Row314EnvelopeFootprintBatch (Node)
open ThreeHeightSixGateCertificates (Form)
set_option maxRecDepth 120000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 4096

def pool3484 (d : Claim) : List Form :=
  if d.form=⟨277426,373248⟩ then [⟨1379092328146,1855425871872⟩] else
  if d.form=⟨1255474,1492992⟩ then [⟨460135862761352914,547187354725515264⟩] else
  []
def table3484 : Table := ⟨Row314NestedSiblingPurchases.circuit3484.caller,pool3484⟩

def pool3502 (d : Claim) : List Form :=
  if d.form=⟨411058,1119744⟩ then [⟨5172307166098,14089640214528⟩] else
  if d.form=⟨1421362,2239488⟩ then [⟨194437884514605082346386,306354878664883681886208⟩] else
  if d.form=⟨1502002,2239488⟩ then [⟨236700404213804807498498962,352920820221946001532911616⟩] else
  if d.form=⟨3211202098,4353564672⟩ then [⟨8734736540308073794006135459021714,11842057663521512016107978581082112⟩] else
  if d.form=⟨639670834,725594112⟩ then [⟨15659620411524537447740369208345490,17763086495282268024161967871623168⟩] else
  if d.form=⟨397806130,725594112⟩ then [⟨9738591579763781439686379917804434,17763086495282268024161967871623168⟩] else
  if d.form=⟨155941426,725594112⟩ then [⟨3817562748003025431632390627263378,17763086495282268024161967871623168⟩] else
  if d.form=⟨104032306,241864704⟩ then [⟨1273394317550780454803794809062290,2960514415880378004026994645270528⟩] else
  if d.form=⟨155047474,161243136⟩ then [⟨136644412438542969784373824815891346,142104691962258144193295742972985344⟩] else
  if d.form=⟨10600498,80621568⟩ then [⟨9342292555686715611213055069258642,71052345981129072096647871486492672⟩] else
  []
def table3502 : Table := ⟨Row314NestedSiblingPurchases.circuit3502.caller,pool3502⟩

def test (n : Node) : Bool := table3484.node n && table3502.node n

theorem safe0 : Safe test Row314CompFiveGraph.part0 :=
  (join (join (join (join (leaf valid0 (by decide +kernel)) (join (leaf valid1 (by decide +kernel)) (leaf valid2 (by decide +kernel)))) (join (leaf valid3 (by decide +kernel)) (join (leaf valid4 (by decide +kernel)) (leaf valid5 (by decide +kernel))))) (join (join (leaf valid6 (by decide +kernel)) (join (leaf valid7 (by decide +kernel)) (leaf valid8 (by decide +kernel)))) (join (leaf valid9 (by decide +kernel)) (join (leaf valid10 (by decide +kernel)) (leaf valid11 (by decide +kernel)))))) (join (join (join (leaf valid12 (by decide +kernel)) (join (leaf valid13 (by decide +kernel)) (leaf valid14 (by decide +kernel)))) (join (leaf valid15 (by decide +kernel)) (join (leaf valid16 (by decide +kernel)) (leaf valid17 (by decide +kernel))))) (join (join (leaf valid18 (by decide +kernel)) (join (leaf valid19 (by decide +kernel)) (leaf valid20 (by decide +kernel)))) (join (leaf valid21 (by decide +kernel)) (join (leaf valid22 (by decide +kernel)) (leaf valid23 (by decide +kernel)))))))

theorem safe1 : Safe test Row314CompFiveGraph.part1 :=
  (join (join (join (join (leaf valid24 (by decide +kernel)) (join (leaf valid25 (by decide +kernel)) (leaf valid26 (by decide +kernel)))) (join (leaf valid27 (by decide +kernel)) (join (leaf valid28 (by decide +kernel)) (leaf valid29 (by decide +kernel))))) (join (join (leaf valid30 (by decide +kernel)) (join (leaf valid31 (by decide +kernel)) (leaf valid32 (by decide +kernel)))) (join (leaf valid33 (by decide +kernel)) (join (leaf valid34 (by decide +kernel)) (leaf valid35 (by decide +kernel)))))) (join (join (join (leaf valid36 (by decide +kernel)) (join (leaf valid37 (by decide +kernel)) (leaf valid38 (by decide +kernel)))) (join (leaf valid39 (by decide +kernel)) (join (leaf valid40 (by decide +kernel)) (leaf valid41 (by decide +kernel))))) (join (join (leaf valid42 (by decide +kernel)) (join (leaf valid43 (by decide +kernel)) (leaf valid44 (by decide +kernel)))) (join (leaf valid45 (by decide +kernel)) (join (leaf valid46 (by decide +kernel)) (leaf valid47 (by decide +kernel)))))))

theorem safe2 : Safe test Row314CompFiveGraph.part2 :=
  (join (join (join (join (leaf valid48 (by decide +kernel)) (join (leaf valid49 (by decide +kernel)) (leaf valid50 (by decide +kernel)))) (join (leaf valid51 (by decide +kernel)) (join (leaf valid52 (by decide +kernel)) (leaf valid53 (by decide +kernel))))) (join (join (leaf valid54 (by decide +kernel)) (join (leaf valid55 (by decide +kernel)) (leaf valid56 (by decide +kernel)))) (join (leaf valid57 (by decide +kernel)) (join (leaf valid58 (by decide +kernel)) (leaf valid59 (by decide +kernel)))))) (join (join (join (leaf valid60 (by decide +kernel)) (join (leaf valid61 (by decide +kernel)) (leaf valid62 (by decide +kernel)))) (join (leaf valid63 (by decide +kernel)) (join (leaf valid64 (by decide +kernel)) (leaf valid65 (by decide +kernel))))) (join (join (leaf valid66 (by decide +kernel)) (join (leaf valid67 (by decide +kernel)) (leaf valid68 (by decide +kernel)))) (join (leaf valid69 (by decide +kernel)) (join (leaf valid70 (by decide +kernel)) (leaf valid71 (by decide +kernel)))))))

theorem safe3 : Safe test Row314CompFiveGraph.part3 :=
  (join (join (join (join (leaf valid72 (by decide +kernel)) (join (leaf valid73 (by decide +kernel)) (leaf valid74 (by decide +kernel)))) (join (leaf valid75 (by decide +kernel)) (join (leaf valid76 (by decide +kernel)) (leaf valid77 (by decide +kernel))))) (join (join (leaf valid78 (by decide +kernel)) (join (leaf valid79 (by decide +kernel)) (leaf valid80 (by decide +kernel)))) (join (leaf valid81 (by decide +kernel)) (join (leaf valid82 (by decide +kernel)) (leaf valid83 (by decide +kernel)))))) (join (join (join (leaf valid84 (by decide +kernel)) (join (leaf valid85 (by decide +kernel)) (leaf valid86 (by decide +kernel)))) (join (leaf valid87 (by decide +kernel)) (join (leaf valid88 (by decide +kernel)) (leaf valid89 (by decide +kernel))))) (join (join (leaf valid90 (by decide +kernel)) (join (leaf valid91 (by decide +kernel)) (leaf valid92 (by decide +kernel)))) (join (leaf valid93 (by decide +kernel)) (join (leaf valid94 (by decide +kernel)) (leaf valid95 (by decide +kernel)))))))

theorem safe4 : Safe test Row314CompFiveGraph.part4 :=
  (join (join (join (join (leaf valid96 (by decide +kernel)) (join (leaf valid97 (by decide +kernel)) (leaf valid98 (by decide +kernel)))) (join (leaf valid99 (by decide +kernel)) (join (leaf valid100 (by decide +kernel)) (leaf valid101 (by decide +kernel))))) (join (join (leaf valid102 (by decide +kernel)) (join (leaf valid103 (by decide +kernel)) (leaf valid104 (by decide +kernel)))) (join (leaf valid105 (by decide +kernel)) (join (leaf valid106 (by decide +kernel)) (leaf valid107 (by decide +kernel)))))) (join (join (join (leaf valid108 (by decide +kernel)) (join (leaf valid109 (by decide +kernel)) (leaf valid110 (by decide +kernel)))) (join (leaf valid111 (by decide +kernel)) (join (leaf valid112 (by decide +kernel)) (leaf valid113 (by decide +kernel))))) (join (join (leaf valid114 (by decide +kernel)) (join (leaf valid115 (by decide +kernel)) (leaf valid116 (by decide +kernel)))) (join (leaf valid117 (by decide +kernel)) (join (leaf valid118 (by decide +kernel)) (leaf valid119 (by decide +kernel)))))))

theorem safe5 : Safe test Row314CompFiveGraph.part5 :=
  (join (join (join (join (leaf valid120 (by decide +kernel)) (join (leaf valid121 (by decide +kernel)) (leaf valid122 (by decide +kernel)))) (join (leaf valid123 (by decide +kernel)) (join (leaf valid124 (by decide +kernel)) (leaf valid125 (by decide +kernel))))) (join (join (leaf valid126 (by decide +kernel)) (join (leaf valid127 (by decide +kernel)) (leaf valid128 (by decide +kernel)))) (join (leaf valid129 (by decide +kernel)) (join (leaf valid130 (by decide +kernel)) (leaf valid131 (by decide +kernel)))))) (join (join (join (leaf valid132 (by decide +kernel)) (join (leaf valid133 (by decide +kernel)) (leaf valid134 (by decide +kernel)))) (join (leaf valid135 (by decide +kernel)) (join (leaf valid136 (by decide +kernel)) (leaf valid137 (by decide +kernel))))) (join (join (leaf valid138 (by decide +kernel)) (join (leaf valid139 (by decide +kernel)) (leaf valid140 (by decide +kernel)))) (join (leaf valid141 (by decide +kernel)) (join (leaf valid142 (by decide +kernel)) (leaf valid143 (by decide +kernel)))))))

theorem safe6 : Safe test Row314CompFiveGraph.part6 :=
  (join (join (join (join (leaf valid144 (by decide +kernel)) (join (leaf valid145 (by decide +kernel)) (leaf valid146 (by decide +kernel)))) (join (leaf valid147 (by decide +kernel)) (join (leaf valid148 (by decide +kernel)) (leaf valid149 (by decide +kernel))))) (join (join (leaf valid150 (by decide +kernel)) (join (leaf valid151 (by decide +kernel)) (leaf valid152 (by decide +kernel)))) (join (leaf valid153 (by decide +kernel)) (join (leaf valid154 (by decide +kernel)) (leaf valid155 (by decide +kernel)))))) (join (join (join (leaf valid156 (by decide +kernel)) (join (leaf valid157 (by decide +kernel)) (leaf valid158 (by decide +kernel)))) (join (leaf valid159 (by decide +kernel)) (join (leaf valid160 (by decide +kernel)) (leaf valid161 (by decide +kernel))))) (join (join (leaf valid162 (by decide +kernel)) (join (leaf valid163 (by decide +kernel)) (leaf valid164 (by decide +kernel)))) (join (leaf valid165 (by decide +kernel)) (join (leaf valid166 (by decide +kernel)) (leaf valid167 (by decide +kernel)))))))

theorem safe7 : Safe test Row314CompFiveGraph.part7 :=
  (join (join (join (join (leaf valid168 (by decide +kernel)) (join (leaf valid169 (by decide +kernel)) (leaf valid170 (by decide +kernel)))) (join (leaf valid171 (by decide +kernel)) (join (leaf valid172 (by decide +kernel)) (leaf valid173 (by decide +kernel))))) (join (join (leaf valid174 (by decide +kernel)) (join (leaf valid175 (by decide +kernel)) (leaf valid176 (by decide +kernel)))) (join (leaf valid177 (by decide +kernel)) (join (leaf valid178 (by decide +kernel)) (leaf valid179 (by decide +kernel)))))) (join (join (join (leaf valid180 (by decide +kernel)) (join (leaf valid181 (by decide +kernel)) (leaf valid182 (by decide +kernel)))) (join (leaf valid183 (by decide +kernel)) (join (leaf valid184 (by decide +kernel)) (leaf valid185 (by decide +kernel))))) (join (join (leaf valid186 (by decide +kernel)) (join (leaf valid187 (by decide +kernel)) (leaf valid188 (by decide +kernel)))) (join (leaf valid189 (by decide +kernel)) (join (leaf valid190 (by decide +kernel)) (leaf valid191 (by decide +kernel)))))))

theorem safe8 : Safe test Row314CompFiveGraph.part8 :=
  (join (join (join (join (leaf valid192 (by decide +kernel)) (join (leaf valid193 (by decide +kernel)) (leaf valid194 (by decide +kernel)))) (join (leaf valid195 (by decide +kernel)) (join (leaf valid196 (by decide +kernel)) (leaf valid197 (by decide +kernel))))) (join (join (leaf valid198 (by decide +kernel)) (join (leaf valid199 (by decide +kernel)) (leaf valid200 (by decide +kernel)))) (join (leaf valid201 (by decide +kernel)) (join (leaf valid202 (by decide +kernel)) (leaf valid203 (by decide +kernel)))))) (join (join (join (leaf valid204 (by decide +kernel)) (join (leaf valid205 (by decide +kernel)) (leaf valid206 (by decide +kernel)))) (join (leaf valid207 (by decide +kernel)) (join (leaf valid208 (by decide +kernel)) (leaf valid209 (by decide +kernel))))) (join (join (leaf valid210 (by decide +kernel)) (join (leaf valid211 (by decide +kernel)) (leaf valid212 (by decide +kernel)))) (join (leaf valid213 (by decide +kernel)) (join (leaf valid214 (by decide +kernel)) (leaf valid215 (by decide +kernel)))))))

theorem safe9 : Safe test Row314CompFiveGraph.part9 :=
  (join (join (join (join (leaf valid216 (by decide +kernel)) (join (leaf valid217 (by decide +kernel)) (leaf valid218 (by decide +kernel)))) (join (leaf valid219 (by decide +kernel)) (join (leaf valid220 (by decide +kernel)) (leaf valid221 (by decide +kernel))))) (join (join (leaf valid222 (by decide +kernel)) (join (leaf valid223 (by decide +kernel)) (leaf valid224 (by decide +kernel)))) (join (leaf valid225 (by decide +kernel)) (join (leaf valid226 (by decide +kernel)) (leaf valid227 (by decide +kernel)))))) (join (join (join (leaf valid228 (by decide +kernel)) (join (leaf valid229 (by decide +kernel)) (leaf valid230 (by decide +kernel)))) (join (leaf valid231 (by decide +kernel)) (join (leaf valid232 (by decide +kernel)) (leaf valid233 (by decide +kernel))))) (join (join (leaf valid234 (by decide +kernel)) (join (leaf valid235 (by decide +kernel)) (leaf valid236 (by decide +kernel)))) (join (leaf valid237 (by decide +kernel)) (join (leaf valid238 (by decide +kernel)) (leaf valid239 (by decide +kernel)))))))

theorem safe10 : Safe test Row314CompFiveGraph.part10 :=
  (join (join (join (join (leaf valid240 (by decide +kernel)) (join (leaf valid241 (by decide +kernel)) (leaf valid242 (by decide +kernel)))) (join (leaf valid243 (by decide +kernel)) (join (leaf valid244 (by decide +kernel)) (leaf valid245 (by decide +kernel))))) (join (join (leaf valid246 (by decide +kernel)) (join (leaf valid247 (by decide +kernel)) (leaf valid248 (by decide +kernel)))) (join (leaf valid249 (by decide +kernel)) (join (leaf valid250 (by decide +kernel)) (leaf valid251 (by decide +kernel)))))) (join (join (join (leaf valid252 (by decide +kernel)) (join (leaf valid253 (by decide +kernel)) (leaf valid254 (by decide +kernel)))) (join (leaf valid255 (by decide +kernel)) (join (leaf valid256 (by decide +kernel)) (leaf valid257 (by decide +kernel))))) (join (join (leaf valid258 (by decide +kernel)) (join (leaf valid259 (by decide +kernel)) (leaf valid260 (by decide +kernel)))) (join (leaf valid261 (by decide +kernel)) (join (leaf valid262 (by decide +kernel)) (leaf valid263 (by decide +kernel)))))))

theorem safe11 : Safe test Row314CompFiveGraph.part11 :=
  (join (join (join (join (leaf valid264 (by decide +kernel)) (join (leaf valid265 (by decide +kernel)) (leaf valid266 (by decide +kernel)))) (join (leaf valid267 (by decide +kernel)) (join (leaf valid268 (by decide +kernel)) (leaf valid269 (by decide +kernel))))) (join (join (leaf valid270 (by decide +kernel)) (join (leaf valid271 (by decide +kernel)) (leaf valid272 (by decide +kernel)))) (join (leaf valid273 (by decide +kernel)) (join (leaf valid274 (by decide +kernel)) (leaf valid275 (by decide +kernel)))))) (join (join (join (leaf valid276 (by decide +kernel)) (join (leaf valid277 (by decide +kernel)) (leaf valid278 (by decide +kernel)))) (join (leaf valid279 (by decide +kernel)) (join (leaf valid280 (by decide +kernel)) (leaf valid281 (by decide +kernel))))) (join (join (leaf valid282 (by decide +kernel)) (join (leaf valid283 (by decide +kernel)) (leaf valid284 (by decide +kernel)))) (join (leaf valid285 (by decide +kernel)) (join (leaf valid286 (by decide +kernel)) (leaf valid287 (by decide +kernel)))))))

theorem safe12 : Safe test Row314CompFiveGraph.part12 :=
  (join (join (join (join (leaf valid288 (by decide +kernel)) (join (leaf valid289 (by decide +kernel)) (leaf valid290 (by decide +kernel)))) (join (leaf valid291 (by decide +kernel)) (join (leaf valid292 (by decide +kernel)) (leaf valid293 (by decide +kernel))))) (join (join (leaf valid294 (by decide +kernel)) (join (leaf valid295 (by decide +kernel)) (leaf valid296 (by decide +kernel)))) (join (leaf valid297 (by decide +kernel)) (join (leaf valid298 (by decide +kernel)) (leaf valid299 (by decide +kernel)))))) (join (join (join (leaf valid300 (by decide +kernel)) (join (leaf valid301 (by decide +kernel)) (leaf valid302 (by decide +kernel)))) (join (leaf valid303 (by decide +kernel)) (join (leaf valid304 (by decide +kernel)) (leaf valid305 (by decide +kernel))))) (join (join (leaf valid306 (by decide +kernel)) (join (leaf valid307 (by decide +kernel)) (leaf valid308 (by decide +kernel)))) (join (leaf valid309 (by decide +kernel)) (join (leaf valid310 (by decide +kernel)) (leaf valid311 (by decide +kernel)))))))

theorem safe13 : Safe test Row314CompFiveGraph.part13 :=
  (join (join (join (join (leaf valid312 (by decide +kernel)) (join (leaf valid313 (by decide +kernel)) (leaf valid314 (by decide +kernel)))) (join (leaf valid315 (by decide +kernel)) (join (leaf valid316 (by decide +kernel)) (leaf valid317 (by decide +kernel))))) (join (join (leaf valid318 (by decide +kernel)) (join (leaf valid319 (by decide +kernel)) (leaf valid320 (by decide +kernel)))) (join (leaf valid321 (by decide +kernel)) (join (leaf valid322 (by decide +kernel)) (leaf valid323 (by decide +kernel)))))) (join (join (join (leaf valid324 (by decide +kernel)) (join (leaf valid325 (by decide +kernel)) (leaf valid326 (by decide +kernel)))) (join (leaf valid327 (by decide +kernel)) (join (leaf valid328 (by decide +kernel)) (leaf valid329 (by decide +kernel))))) (join (join (leaf valid330 (by decide +kernel)) (join (leaf valid331 (by decide +kernel)) (leaf valid332 (by decide +kernel)))) (join (leaf valid333 (by decide +kernel)) (join (leaf valid334 (by decide +kernel)) (leaf valid335 (by decide +kernel)))))))

theorem safe14 : Safe test Row314CompFiveGraph.part14 :=
  (join (join (join (join (leaf valid336 (by decide +kernel)) (join (leaf valid337 (by decide +kernel)) (leaf valid338 (by decide +kernel)))) (join (leaf valid339 (by decide +kernel)) (join (leaf valid340 (by decide +kernel)) (leaf valid341 (by decide +kernel))))) (join (join (leaf valid342 (by decide +kernel)) (join (leaf valid343 (by decide +kernel)) (leaf valid344 (by decide +kernel)))) (join (leaf valid345 (by decide +kernel)) (join (leaf valid346 (by decide +kernel)) (leaf valid347 (by decide +kernel)))))) (join (join (join (leaf valid348 (by decide +kernel)) (join (leaf valid349 (by decide +kernel)) (leaf valid350 (by decide +kernel)))) (join (leaf valid351 (by decide +kernel)) (join (leaf valid352 (by decide +kernel)) (leaf valid353 (by decide +kernel))))) (join (join (leaf valid354 (by decide +kernel)) (join (leaf valid355 (by decide +kernel)) (leaf valid356 (by decide +kernel)))) (join (leaf valid357 (by decide +kernel)) (join (leaf valid358 (by decide +kernel)) (leaf valid359 (by decide +kernel)))))))

theorem safe15 : Safe test Row314CompFiveGraph.part15 :=
  (join (join (join (join (leaf valid360 (by decide +kernel)) (join (leaf valid361 (by decide +kernel)) (leaf valid362 (by decide +kernel)))) (join (leaf valid363 (by decide +kernel)) (join (leaf valid364 (by decide +kernel)) (leaf valid365 (by decide +kernel))))) (join (join (leaf valid366 (by decide +kernel)) (join (leaf valid367 (by decide +kernel)) (leaf valid368 (by decide +kernel)))) (join (leaf valid369 (by decide +kernel)) (join (leaf valid370 (by decide +kernel)) (leaf valid371 (by decide +kernel)))))) (join (join (join (leaf valid372 (by decide +kernel)) (join (leaf valid373 (by decide +kernel)) (leaf valid374 (by decide +kernel)))) (join (leaf valid375 (by decide +kernel)) (join (leaf valid376 (by decide +kernel)) (leaf valid377 (by decide +kernel))))) (join (join (leaf valid378 (by decide +kernel)) (join (leaf valid379 (by decide +kernel)) (leaf valid380 (by decide +kernel)))) (join (leaf valid381 (by decide +kernel)) (join (leaf valid382 (by decide +kernel)) (leaf valid383 (by decide +kernel)))))))

theorem safe16 : Safe test Row314CompFiveGraph.part16 :=
  (join (join (join (join (leaf valid384 (by decide +kernel)) (join (leaf valid385 (by decide +kernel)) (leaf valid386 (by decide +kernel)))) (join (leaf valid387 (by decide +kernel)) (join (leaf valid388 (by decide +kernel)) (leaf valid389 (by decide +kernel))))) (join (join (leaf valid390 (by decide +kernel)) (join (leaf valid391 (by decide +kernel)) (leaf valid392 (by decide +kernel)))) (join (leaf valid393 (by decide +kernel)) (join (leaf valid394 (by decide +kernel)) (leaf valid395 (by decide +kernel)))))) (join (join (join (leaf valid396 (by decide +kernel)) (join (leaf valid397 (by decide +kernel)) (leaf valid398 (by decide +kernel)))) (join (leaf valid399 (by decide +kernel)) (join (leaf valid400 (by decide +kernel)) (leaf valid401 (by decide +kernel))))) (join (join (leaf valid402 (by decide +kernel)) (join (leaf valid403 (by decide +kernel)) (leaf valid404 (by decide +kernel)))) (join (leaf valid405 (by decide +kernel)) (join (leaf valid406 (by decide +kernel)) (leaf valid407 (by decide +kernel)))))))

theorem safe17 : Safe test Row314CompFiveGraph.part17 :=
  (join (join (join (join (leaf valid408 (by decide +kernel)) (join (leaf valid409 (by decide +kernel)) (leaf valid410 (by decide +kernel)))) (join (leaf valid411 (by decide +kernel)) (join (leaf valid412 (by decide +kernel)) (leaf valid413 (by decide +kernel))))) (join (join (leaf valid414 (by decide +kernel)) (join (leaf valid415 (by decide +kernel)) (leaf valid416 (by decide +kernel)))) (join (leaf valid417 (by decide +kernel)) (join (leaf valid418 (by decide +kernel)) (leaf valid419 (by decide +kernel)))))) (join (join (join (leaf valid420 (by decide +kernel)) (join (leaf valid421 (by decide +kernel)) (leaf valid422 (by decide +kernel)))) (join (leaf valid423 (by decide +kernel)) (join (leaf valid424 (by decide +kernel)) (leaf valid425 (by decide +kernel))))) (join (join (leaf valid426 (by decide +kernel)) (join (leaf valid427 (by decide +kernel)) (leaf valid428 (by decide +kernel)))) (join (leaf valid429 (by decide +kernel)) (join (leaf valid430 (by decide +kernel)) (leaf valid431 (by decide +kernel)))))))

theorem safe18 : Safe test Row314CompFiveGraph.part18 :=
  (join (join (join (join (leaf valid432 (by decide +kernel)) (join (leaf valid433 (by decide +kernel)) (leaf valid434 (by decide +kernel)))) (join (leaf valid435 (by decide +kernel)) (join (leaf valid436 (by decide +kernel)) (leaf valid437 (by decide +kernel))))) (join (join (leaf valid438 (by decide +kernel)) (join (leaf valid439 (by decide +kernel)) (leaf valid440 (by decide +kernel)))) (join (leaf valid441 (by decide +kernel)) (join (leaf valid442 (by decide +kernel)) (leaf valid443 (by decide +kernel)))))) (join (join (join (leaf valid444 (by decide +kernel)) (join (leaf valid445 (by decide +kernel)) (leaf valid446 (by decide +kernel)))) (join (leaf valid447 (by decide +kernel)) (join (leaf valid448 (by decide +kernel)) (leaf valid449 (by decide +kernel))))) (join (join (leaf valid450 (by decide +kernel)) (join (leaf valid451 (by decide +kernel)) (leaf valid452 (by decide +kernel)))) (join (leaf valid453 (by decide +kernel)) (join (leaf valid454 (by decide +kernel)) (leaf valid455 (by decide +kernel)))))))

theorem safe19 : Safe test Row314CompFiveGraph.part19 :=
  (join (join (join (join (leaf valid456 (by decide +kernel)) (join (leaf valid457 (by decide +kernel)) (leaf valid458 (by decide +kernel)))) (join (leaf valid459 (by decide +kernel)) (join (leaf valid460 (by decide +kernel)) (leaf valid461 (by decide +kernel))))) (join (join (leaf valid462 (by decide +kernel)) (join (leaf valid463 (by decide +kernel)) (leaf valid464 (by decide +kernel)))) (join (leaf valid465 (by decide +kernel)) (join (leaf valid466 (by decide +kernel)) (leaf valid467 (by decide +kernel)))))) (join (join (join (leaf valid468 (by decide +kernel)) (join (leaf valid469 (by decide +kernel)) (leaf valid470 (by decide +kernel)))) (join (leaf valid471 (by decide +kernel)) (join (leaf valid472 (by decide +kernel)) (leaf valid473 (by decide +kernel))))) (join (join (leaf valid474 (by decide +kernel)) (join (leaf valid475 (by decide +kernel)) (leaf valid476 (by decide +kernel)))) (join (leaf valid477 (by decide +kernel)) (join (leaf valid478 (by decide +kernel)) (leaf valid479 (by decide +kernel)))))))

theorem safe20 : Safe test Row314CompFiveGraph.part20 :=
  (join (join (join (join (leaf valid480 (by decide +kernel)) (join (leaf valid481 (by decide +kernel)) (leaf valid482 (by decide +kernel)))) (join (leaf valid483 (by decide +kernel)) (join (leaf valid484 (by decide +kernel)) (leaf valid485 (by decide +kernel))))) (join (join (leaf valid486 (by decide +kernel)) (join (leaf valid487 (by decide +kernel)) (leaf valid488 (by decide +kernel)))) (join (leaf valid489 (by decide +kernel)) (join (leaf valid490 (by decide +kernel)) (leaf valid491 (by decide +kernel)))))) (join (join (join (leaf valid492 (by decide +kernel)) (join (leaf valid493 (by decide +kernel)) (leaf valid494 (by decide +kernel)))) (join (leaf valid495 (by decide +kernel)) (join (leaf valid496 (by decide +kernel)) (leaf valid497 (by decide +kernel))))) (join (join (leaf valid498 (by decide +kernel)) (join (leaf valid499 (by decide +kernel)) (leaf valid500 (by decide +kernel)))) (join (leaf valid501 (by decide +kernel)) (join (leaf valid502 (by decide +kernel)) (leaf valid503 (by decide +kernel)))))))

theorem safe21 : Safe test Row314CompFiveGraph.part21 :=
  (join (join (join (join (leaf valid504 (by decide +kernel)) (join (leaf valid505 (by decide +kernel)) (leaf valid506 (by decide +kernel)))) (join (leaf valid507 (by decide +kernel)) (join (leaf valid508 (by decide +kernel)) (leaf valid509 (by decide +kernel))))) (join (join (leaf valid510 (by decide +kernel)) (join (leaf valid511 (by decide +kernel)) (leaf valid512 (by decide +kernel)))) (join (leaf valid513 (by decide +kernel)) (join (leaf valid514 (by decide +kernel)) (leaf valid515 (by decide +kernel)))))) (join (join (join (leaf valid516 (by decide +kernel)) (join (leaf valid517 (by decide +kernel)) (leaf valid518 (by decide +kernel)))) (join (leaf valid519 (by decide +kernel)) (join (leaf valid520 (by decide +kernel)) (leaf valid521 (by decide +kernel))))) (join (join (leaf valid522 (by decide +kernel)) (join (leaf valid523 (by decide +kernel)) (leaf valid524 (by decide +kernel)))) (join (leaf valid525 (by decide +kernel)) (join (leaf valid526 (by decide +kernel)) (leaf valid527 (by decide +kernel)))))))

theorem safe22 : Safe test Row314CompFiveGraph.part22 :=
  (join (join (join (join (leaf valid528 (by decide +kernel)) (join (leaf valid529 (by decide +kernel)) (leaf valid530 (by decide +kernel)))) (join (leaf valid531 (by decide +kernel)) (join (leaf valid532 (by decide +kernel)) (leaf valid533 (by decide +kernel))))) (join (join (leaf valid534 (by decide +kernel)) (join (leaf valid535 (by decide +kernel)) (leaf valid536 (by decide +kernel)))) (join (leaf valid537 (by decide +kernel)) (join (leaf valid538 (by decide +kernel)) (leaf valid539 (by decide +kernel)))))) (join (join (join (leaf valid540 (by decide +kernel)) (join (leaf valid541 (by decide +kernel)) (leaf valid542 (by decide +kernel)))) (join (leaf valid543 (by decide +kernel)) (join (leaf valid544 (by decide +kernel)) (leaf valid545 (by decide +kernel))))) (join (join (leaf valid546 (by decide +kernel)) (join (leaf valid547 (by decide +kernel)) (leaf valid548 (by decide +kernel)))) (join (leaf valid549 (by decide +kernel)) (join (leaf valid550 (by decide +kernel)) (leaf valid551 (by decide +kernel)))))))

theorem safe23 : Safe test Row314CompFiveGraph.part23 :=
  (join (join (join (join (leaf valid552 (by decide +kernel)) (join (leaf valid553 (by decide +kernel)) (leaf valid554 (by decide +kernel)))) (join (leaf valid555 (by decide +kernel)) (join (leaf valid556 (by decide +kernel)) (leaf valid557 (by decide +kernel))))) (join (join (leaf valid558 (by decide +kernel)) (join (leaf valid559 (by decide +kernel)) (leaf valid560 (by decide +kernel)))) (join (leaf valid561 (by decide +kernel)) (join (leaf valid562 (by decide +kernel)) (leaf valid563 (by decide +kernel)))))) (join (join (join (leaf valid564 (by decide +kernel)) (join (leaf valid565 (by decide +kernel)) (leaf valid566 (by decide +kernel)))) (join (leaf valid567 (by decide +kernel)) (join (leaf valid568 (by decide +kernel)) (leaf valid569 (by decide +kernel))))) (join (join (leaf valid570 (by decide +kernel)) (join (leaf valid571 (by decide +kernel)) (leaf valid572 (by decide +kernel)))) (join (leaf valid573 (by decide +kernel)) (join (leaf valid574 (by decide +kernel)) (leaf valid575 (by decide +kernel)))))))

theorem safe24 : Safe test Row314CompFiveGraph.part24 :=
  (join (join (join (join (leaf valid576 (by decide +kernel)) (join (leaf valid577 (by decide +kernel)) (leaf valid578 (by decide +kernel)))) (join (leaf valid579 (by decide +kernel)) (join (leaf valid580 (by decide +kernel)) (leaf valid581 (by decide +kernel))))) (join (join (leaf valid582 (by decide +kernel)) (join (leaf valid583 (by decide +kernel)) (leaf valid584 (by decide +kernel)))) (join (leaf valid585 (by decide +kernel)) (join (leaf valid586 (by decide +kernel)) (leaf valid587 (by decide +kernel)))))) (join (join (join (leaf valid588 (by decide +kernel)) (join (leaf valid589 (by decide +kernel)) (leaf valid590 (by decide +kernel)))) (join (leaf valid591 (by decide +kernel)) (join (leaf valid592 (by decide +kernel)) (leaf valid593 (by decide +kernel))))) (join (join (leaf valid594 (by decide +kernel)) (join (leaf valid595 (by decide +kernel)) (leaf valid596 (by decide +kernel)))) (join (leaf valid597 (by decide +kernel)) (join (leaf valid598 (by decide +kernel)) (leaf valid599 (by decide +kernel)))))))

theorem safe25 : Safe test Row314CompFiveGraph.part25 :=
  (join (join (join (join (leaf valid600 (by decide +kernel)) (leaf valid601 (by decide +kernel))) (join (leaf valid602 (by decide +kernel)) (join (leaf valid603 (by decide +kernel)) (leaf valid604 (by decide +kernel))))) (join (join (leaf valid605 (by decide +kernel)) (leaf valid606 (by decide +kernel))) (join (leaf valid607 (by decide +kernel)) (join (leaf valid608 (by decide +kernel)) (leaf valid609 (by decide +kernel)))))) (join (join (join (leaf valid610 (by decide +kernel)) (leaf valid611 (by decide +kernel))) (join (leaf valid612 (by decide +kernel)) (join (leaf valid613 (by decide +kernel)) (leaf valid614 (by decide +kernel))))) (join (join (leaf valid615 (by decide +kernel)) (join (leaf valid616 (by decide +kernel)) (leaf valid617 (by decide +kernel)))) (join (leaf valid618 (by decide +kernel)) (join (leaf valid619 (by decide +kernel)) (leaf valid620 (by decide +kernel)))))))

theorem safe : Safe test Row314CompFiveGraph.book :=
  (join (join (join (join safe0 (join safe1 safe2)) (join safe3 (join safe4 safe5))) (join (join safe6 (join safe7 safe8)) (join (join safe9 safe10) (join safe11 safe12)))) (join (join (join safe13 (join safe14 safe15)) (join safe16 (join safe17 safe18))) (join (join safe19 (join safe20 safe21)) (join (join safe22 safe23) (join safe24 safe25)))))

theorem safe3484 : Safe table3484.node Row314CompFiveGraph.book := by
  intro i n found
  exact (Bool.and_eq_true_iff.mp (safe i n found)).1

theorem safe3502 : Safe table3502.node Row314CompFiveGraph.book := by
  intro i n found
  exact (Bool.and_eq_true_iff.mp (safe i n found)).2

#print axioms safe3484
#print axioms safe3502
end CollatzConjecture.Row314NestedOriginTables

namespace CollatzConjecture.Row314NestedOutsideShield
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314FootRank (Foot CompanionBook)
open Row314NestedSiblingPurchases (circuit3484 circuit3502)
open Row314CommonRank (parent)
open Row314NestedSiblingRule (Base Mark)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 4096

def clear (g : Gate) : Bool :=
  decide (Avoids circuit3484.caller.constant circuit3484.caller.slope g.form.slope (g.form.constant%g.form.slope)) &&
  decide (Avoids circuit3502.caller.constant circuit3502.caller.slope g.form.slope (g.form.constant%g.form.slope))

theorem registry {gs : List Gate} (member : CompanionBook gs) : gs.all clear=true := by
  cases member <;> decide +kernel

theorem outside3484 (t : ℕ) : ¬Foot (value circuit3484.caller t) := by
  rintro ⟨gs,book,g,member,con⟩
  have clear := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (registry book) g member)).1
  exact (avoids_at (of_decide_eq_true clear) t) con

theorem outside3502 (t : ℕ) : ¬Foot (value circuit3502.caller t) := by
  rintro ⟨gs,book,g,member,con⟩
  have clear := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (registry book) g member)).2
  exact (avoids_at (of_decide_eq_true clear) t) con

/-- A surviving H1 caller outside the older Foot catalogue is on the actual
discounted branch for any choice of the costed residual-owner predicate. -/
theorem marked_of_outside {extra : ℕ → Prop} {h : ℕ}
    (cb : Row314CostlyTerminalLift.Callback (Base extra) (Mark extra) h)
    (off : ¬Foot (parent h)) : Mark extra (parent h) := by
  rcases cb with ⟨res,one⟩ | marked
  · have phase : (82+288*h)%576=82 := one.1
    rcases res.1 with ⟨_,sh⟩ | ⟨five,_⟩
    · exact (off (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset sh))).elim
    · omega
  · exact marked

#print axioms outside3484
#print axioms outside3502
#print axioms marked_of_outside
end CollatzConjecture.Row314NestedOutsideShield
