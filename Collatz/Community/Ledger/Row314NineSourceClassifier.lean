import Collatz.Community.Ledger.Row314CompFiveGraph

namespace CollatzConjecture.Row314NineSourceClassifier

namespace Core
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open Row314AffineTerminals (Terminal)

private structure State where
  index : ℕ
  claim : Claim
  parameter : Form

private def sameClaim (a b : Claim) : Prop := a.form=b.form ∧ a.fee=b.fee
private instance (a b : Claim) : Decidable (sameClaim a b) := by unfold sameClaim; infer_instance

private def apart (f g : Form) : Prop :=
  f.constant % Nat.gcd f.slope g.slope ≠ g.constant % Nat.gcd f.slope g.slope
private instance (f g : Form) : Decidable (apart f g) := by unfold apart; infer_instance

private theorem apart_ne {f g : Form} (h : apart f g) (u t : ℕ) : value f u≠value g t := by
  intro eq
  have hf := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left f.slope g.slope)
  have hg := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right f.slope g.slope)
  apply h
  have hm := congrArg (fun x => x % Nat.gcd f.slope g.slope) eq
  simpa [value,Nat.add_mod,Nat.mul_mod,hf,hg] using hm

/-- Positive slope is essential: it makes the original natural parameter unique. -/
private def composes (f parameter target : Form) : Prop :=
  0<f.slope ∧ f.constant+f.slope*parameter.constant=target.constant ∧
    f.slope*parameter.slope=target.slope
private instance (f parameter target : Form) : Decidable (composes f parameter target) := by
  unfold composes; infer_instance

private theorem parameter_eq {f p c : Form} (good : composes f p c) {u t : ℕ}
    (eq : value f u=value c t) : u=value p t := by
  have tune : value f (value p t)=value c t := by
    calc
      _ = (f.constant+f.slope*p.constant)+(f.slope*p.slope)*t := by unfold value; ring
      _ = _ := by simp only [value,good.2.1,good.2.2]
  have hm : f.slope*u=f.slope*value p t := by
    exact Nat.add_left_cancel (show f.constant+f.slope*u=f.constant+f.slope*value p t from eq.trans tune.symm)
  rcases lt_trichotomy u (value p t) with lt | same | gt
  · have strict := Nat.mul_lt_mul_of_pos_left lt good.1
    omega
  · exact same
  · have strict := Nat.mul_lt_mul_of_pos_left gt good.1
    omega

private def primitiveOK (target : Form) (states : List State) (i : ℕ) (e : Edge) : Prop :=
  match e.prior with
  | some _ => True
  | none => apart e.gate.form target ∨
      states.any (fun s => decide (i=s.index ∧ composes e.gate.form s.parameter target))=true
private instance (target : Form) (states : List State) (i : ℕ) (e : Edge) :
    Decidable (primitiveOK target states i e) := by unfold primitiveOK; split <;> infer_instance

private def rebase (d : Claim) (e : Edge) : Form :=
  ⟨offset d.form e.gate.form,stride d.form e.gate.form⟩

private def referenceOK (header : Header) (states : List State) (child : State)
    (i : ℕ) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => True
  | some k => match (n.claims header)[k]? with
    | none => True
    | some d => ¬sameClaim d child.claim ∨ apart (rebase d e) child.parameter ∨
        states.any (fun s => decide (i=s.index ∧ composes (rebase d e) s.parameter child.parameter))=true
private instance (header : Header) (states : List State) (child : State)
    (i : ℕ) (n : Node) (e : Edge) : Decidable (referenceOK header states child i n e) := by
  unfold referenceOK
  split
  · infer_instance
  · split <;> infer_instance

private def stateNodeOK (header : Header) (states : List State) (child : State)
    (i : ℕ) (n : Node) : Prop :=
  child.index ∉ n.deps ∨ n.edges.all (fun e => decide (referenceOK header states child i n e))=true
private instance (header : Header) (states : List State) (child : State)
    (i : ℕ) (n : Node) : Decidable (stateNodeOK header states child i n) := by
  unfold stateNodeOK; infer_instance

private def NodeOK (header : Header) (targets : List Form) (states : List State) (i : ℕ) (n : Node) : Prop :=
  targets.all (fun target => n.edges.all (fun e => decide (primitiveOK target states i e)))=true ∧
  states.all (fun child => decide (stateNodeOK header states child i n))=true
private instance (header : Header) (targets : List Form) (states : List State) (i : ℕ) (n : Node) :
    Decidable (NodeOK header targets states i n) := by unfold NodeOK; infer_instance

private def checkNodes (header : Header) (targets : List Form) (states : List State) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => decide (NodeOK header targets states i n) && checkNodes header targets states (i+1) ns

private def GetOK (header : Header) (targets : List Form) (states : List State)
    (start : ℕ) (get : ℕ → Option Node) : Prop :=
  ∀ k n,get k=some n → NodeOK header targets states (start+k) n

private theorem cg {header : Header} {targets : List Form} {states : List State}
    {start : ℕ} {nodes : List Node}
    (ok : checkNodes header targets states start nodes=true) :
    GetOK header targets states start (fun k => nodes[k]?) := by
  intro k n hit
  induction nodes generalizing start k with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have nx : x=n := by simpa using hit
      subst n
      simpa using of_decide_eq_true head
    | succ k =>
      have rest : xs[k]?=some n := by simpa using hit
      have result := ih tail k rest
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

private theorem ag {header : Header} {targets : List Form} {states : List State}
    {start a : ℕ} {f g : ℕ → Option Node}
    (hf : GetOK header targets states start f)
    (hg : GetOK header targets states (start+a) g) :
    GetOK header targets states start (fun k => if k<a then f k else g (k-a)) := by
  intro k n hit
  by_cases lt : k<a
  · exact hf k n (by simpa [lt] using hit)
  · have eq : start+a+(k-a)=start+k := by omega
    have result := hg (k-a) n (by simpa [lt] using hit)
    simpa only [eq] using result

/-- Full Claim equality comes from the actual via child index and its header.
The result retains the original parameter t of the chosen target. -/
private theorem terminal_states {header : Header} {targets : List Form} {states : List State}
    {get : ℕ → Option Node} (ok : GetOK header targets states 0 get)
    (headers : ∀ s ∈ states,header s.index=some s.claim)
    {i u c : ℕ} (term : Terminal get header i u c) :
    ∀ t target,target ∈ targets → c=value target t →
      ∃ s ∈ states,i=s.index ∧ u=value s.parameter t := by
  induction term with
  | @primitive i u n e hit mem bare =>
    intro t target known eq
    have good : NodeOK header targets states i n := by simpa using ok i n hit
    have row := List.all_eq_true.mp good.1 target known
    have safe : primitiveOK target states i e :=
      of_decide_eq_true (List.all_eq_true.mp row e mem)
    simp only [primitiveOK,bare] at safe
    rcases safe with separate | witnesses
    · exact False.elim (apart_ne separate u t eq)
    · obtain ⟨s,hs,checked⟩ := List.any_eq_true.mp witnesses
      obtain ⟨index,composite⟩ := of_decide_eq_true checked
      exact ⟨s,hs,index,parameter_eq composite eq⟩
  | @via i u n e k d j c hit mem ref dep member index below ih =>
    intro t target known eq
    have good : NodeOK header targets states i n := by simpa using ok i n hit
    obtain ⟨child,hc,rfl,parameter⟩ := ih t target known eq
    have dc : d=child.claim := by
      rw [headers child hc] at index
      exact (Option.some.inj index).symm
    have relevant : stateNodeOK header states child i n :=
      of_decide_eq_true (List.all_eq_true.mp good.2 child hc)
    rcases relevant with absent | edges
    · exact False.elim (absent member)
    have safe : referenceOK header states child i n e :=
      of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [referenceOK,ref,dep] at safe
    rcases safe with wrong | separate | witnesses
    · exact False.elim (wrong (by rw [dc]; exact ⟨rfl,rfl⟩))
    · exact False.elim (apart_ne separate u t parameter)
    · obtain ⟨s,hs,checked⟩ := List.any_eq_true.mp witnesses
      obtain ⟨index,composite⟩ := of_decide_eq_true checked
      exact ⟨s,hs,index,parameter_eq composite parameter⟩

end Core

namespace Quick
open ThreeHeightSixGateCertificates (Form)
open Row314EnvelopePaths (Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Core (State apart primitiveOK stateNodeOK)

private def QuickApart (modulus : ℕ) (targets : List Form) (f : Form) : Prop :=
  let g := Nat.gcd f.slope modulus
  targets.all (fun target => decide (f.constant%g≠target.constant%g))=true
private instance (modulus : ℕ) (targets : List Form) (f : Form) :
    Decidable (QuickApart modulus targets f) := by unfold QuickApart; infer_instance

private theorem quick_apart {modulus : ℕ} {targets : List Form} {f target : Form}
    (common : ∀ target ∈ targets,modulus∣target.slope)
    (known : target ∈ targets) (quick : QuickApart modulus targets f) :
    apart f target := by
  have different : f.constant%Nat.gcd f.slope modulus≠
      target.constant%Nat.gcd f.slope modulus :=
    of_decide_eq_true (List.all_eq_true.mp quick target known)
  have divides : Nat.gcd f.slope modulus∣Nat.gcd f.slope target.slope :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (common target known))
  intro same
  have equal := congrArg (fun n : ℕ => n%Nat.gcd f.slope modulus) same
  rw [Nat.mod_mod_of_dvd _ divides,Nat.mod_mod_of_dvd _ divides] at equal
  exact different equal

private def primitiveBundleOK (modulus : ℕ) (targets : List Form) (states : List State)
    (i : ℕ) (e : Edge) : Prop :=
  match e.prior with
  | some _ => True
  | none => QuickApart modulus targets e.gate.form ∨
      targets.all (fun target => decide (primitiveOK target states i e))=true
private instance (modulus : ℕ) (targets : List Form) (states : List State) (i : ℕ) (e : Edge) :
    Decidable (primitiveBundleOK modulus targets states i e) := by
  unfold primitiveBundleOK; split <;> infer_instance

private def NodeOK (header : Header) (modulus : ℕ) (targets : List Form) (states : List State)
    (i : ℕ) (n : Node) : Prop :=
  n.edges.all (fun e => decide (primitiveBundleOK modulus targets states i e))=true ∧
    states.all (fun child => decide (stateNodeOK header states child i n))=true
private instance (header : Header) (modulus : ℕ) (targets : List Form) (states : List State)
    (i : ℕ) (n : Node) : Decidable (NodeOK header modulus targets states i n) := by
  unfold NodeOK; infer_instance

private theorem node_sound {header : Header} {modulus : ℕ} {targets : List Form}
    {states : List State} {i : ℕ} {n : Node}
    (common : ∀ target ∈ targets,modulus∣target.slope)
    (checked : NodeOK header modulus targets states i n) :
    Core.NodeOK header targets states i n := by
  refine ⟨?_,checked.2⟩
  apply List.all_eq_true.mpr
  intro target known
  apply List.all_eq_true.mpr
  intro e member
  apply decide_eq_true
  have safe : primitiveBundleOK modulus targets states i e :=
    of_decide_eq_true (List.all_eq_true.mp checked.1 e member)
  cases prior : e.prior with
  | some k => simp only [primitiveOK,prior]
  | none =>
    simp only [primitiveBundleOK,prior] at safe
    simp only [primitiveOK,prior]
    rcases safe with quick | full
    · exact Or.inl (quick_apart common known quick)
    · have old : primitiveOK target states i e :=
        of_decide_eq_true (List.all_eq_true.mp full target known)
      simpa only [primitiveOK,prior] using old

private def checkNodes (header : Header) (modulus : ℕ) (targets : List Form) (states : List State) :
    ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => decide (NodeOK header modulus targets states i n) &&
      checkNodes header modulus targets states (i+1) ns

private def GetOK (header : Header) (modulus : ℕ) (targets : List Form) (states : List State)
    (start : ℕ) (get : ℕ → Option Node) : Prop :=
  ∀ k n,get k=some n → NodeOK header modulus targets states (start+k) n

private theorem cg {header : Header} {modulus : ℕ} {targets : List Form}
    {states : List State} {start : ℕ} {nodes : List Node}
    (ok : checkNodes header modulus targets states start nodes=true) :
    GetOK header modulus targets states start (fun k => nodes[k]?) := by
  intro k n hit
  induction nodes generalizing start k with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have nx : x=n := by simpa using hit
      subst n
      simpa using of_decide_eq_true head
    | succ k =>
      have rest : xs[k]?=some n := by simpa using hit
      have result := ih tail k rest
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

private theorem ag {header : Header} {modulus : ℕ} {targets : List Form} {states : List State}
    {start a : ℕ} {f g : ℕ → Option Node}
    (hf : GetOK header modulus targets states start f)
    (hg : GetOK header modulus targets states (start+a) g) :
    GetOK header modulus targets states start (fun k => if k<a then f k else g (k-a)) := by
  intro k n hit
  by_cases lt : k<a
  · exact hf k n (by simpa [lt] using hit)
  · have eq : start+a+(k-a)=start+k := by omega
    have result := hg (k-a) n (by simpa [lt] using hit)
    simpa only [eq] using result

private theorem get_sound {header : Header} {modulus : ℕ} {targets : List Form} {states : List State}
    {start : ℕ} {get : ℕ → Option Node}
    (common : ∀ target ∈ targets,modulus∣target.slope)
    (ok : GetOK header modulus targets states start get) :
    Core.GetOK header targets states start get := by
  intro k n hit
  exact node_sound common (ok k n hit)

end Quick

namespace Data
open ThreeHeightSixGateCertificates (Form value)
open Core (State)
open Row314CompFiveData (header)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

private def positions : List ℕ := [36,51,87,89,35,11,72,97,60]
private def targets : List Form := [
  ⟨4779864342088762682747181077029242803602,5168038447611752913850001850369979711488⟩,
  ⟨387169011709189777302521667239368667612818,418611114256551986021850149879968356630528⟩,
  ⟨64528168618198300368071096788761317027602,69768519042758664336975024979994726105088⟩,
  ⟨213676587138567700545228510396562,231029321891594808422774159179776⟩,
  ⟨2688673692424929009045289355828949076882,2907021626781611014040626040833113587712⟩,
  ⟨1086815323580768263752160402,1175075896665419557814403072⟩,
  ⟨47261842249656958277394169971729228178,51099989533270506106182879624019574784⟩,
  ⟨53419146784641925136307172183186,57757330472898702105693539794944⟩,
  ⟨2225797782693413404164454470034,2406555436370779254403897491456⟩]
private def states : List State := [
  ⟨25,⟨⟨300466,746496⟩,3641⟩,⟨19654501656191556960089,21250649172913403461632⟩⟩,
  ⟨40,⟨⟨1190962,1492992⟩,58255⟩,⟨741932594231137849115376772206,802185145456926418134632497152⟩⟩,
  ⟨49,⟨⟨268210,1119744⟩,100663296⟩,⟨419296035332086548481892,453347182355485940514816⟩⟩,
  ⟨70,⟨⟨388018,746496⟩,11728300729437⟩,⟨7370438121071833860033,7968993439842526298112⟩⟩,
  ⟨79,⟨⟨1161010,1492992⟩,77673⟩,⟨834674168510030080254769677969,902458288639042220401461559296⟩⟩,
  ⟨89,⟨⟨268210,373248⟩,182399631658361502⟩,⟨1257888105996259645445676,1360041547066457821544448⟩⟩,
  ⟨91,⟨⟨295858,373248⟩,134217747⟩,⟨5935460753849102411105211919830,6417481163655411345077059977216⟩⟩,
  ⟨96,⟨⟨470962,497664⟩,77309422272⟩,⟨7728464523241018764459911353,8356095265176316855569088512⟩⟩,
  ⟨126,⟨⟨549298,1119744⟩,147576175988041580544⟩,⟨390499863151541,422212465065984⟩⟩,
  ⟨147,⟨⟨544690,1492992⟩,743620012647989913955347406⟩,⟨145869883486595540855321688141761560,157716017077995389216613826000060416⟩⟩,
  ⟨150,⟨⟨779698,1492992⟩,2594075858162648654⟩,⟨76775397094498264436,83010348331692982272⟩⟩,
  ⟨153,⟨⟨1286578,1492992⟩,127504151657738147677151⟩,⟨1561999452606165,1688849860263936⟩⟩,
  ⟨384,⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩,⟨1939633,2097152⟩⟩,
  ⟨1453,⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,⟨0,1⟩⟩,
  ⟨1957,⟨⟨165682,497664⟩,1366⟩,⟨2504022505530090240764309033909,2707374865917126661204384677888⟩⟩,
  ⟨2074,⟨⟨1286578,1492992⟩,44531199705696⟩,⟨1561999452606165,1688849860263936⟩⟩,
  ⟨2124,⟨⟨414514,746496⟩,220503917077181014383351266373643375889567⟩,⟨1669348337020060160509539355939,1804916577278084440802923118592⟩⟩]
private theorem headers_match : ∀ s ∈ states,header s.index=some s.claim := by
  intro s mem
  simp only [states,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

end Data

namespace Modulus
open ThreeHeightSixGateCertificates (Form)
open Data (targets states)
private def modulus : ℕ := 1175075896665419557814403072
private theorem modulus_divides : ∀ target ∈ targets,modulus∣target.slope := by
  intro target known
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

end Modulus

namespace Quick
open Row314CompFiveData
open Data (targets states)
open Modulus (modulus)
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
private abbrev ck : ℕ → List Row314EnvelopeFootprintBatch.Node → Bool :=
  checkNodes Row314CompFiveData.header Modulus.modulus Data.targets Data.states
private abbrev go := GetOK Row314CompFiveData.header Modulus.modulus Data.targets Data.states
private theorem c0 : ck 0 chunk0=true := by decide +kernel
private theorem c1 : ck 20 chunk1=true := by decide +kernel
private theorem c2 : ck 38 chunk2=true := by decide +kernel
private theorem c3 : ck 52 chunk3=true := by decide +kernel
private theorem c4 : ck 63 chunk4=true := by decide +kernel
private theorem c5 : ck 78 chunk5=true := by decide +kernel
private theorem c6 : ck 90 chunk6=true := by decide +kernel
private theorem c7 : ck 94 chunk7=true := by decide +kernel
private theorem c8 : ck 99 chunk8=true := by decide +kernel
private theorem c9 : ck 104 chunk9=true := by decide +kernel
private theorem c10 : ck 108 chunk10=true := by decide +kernel
private theorem c11 : ck 113 chunk11=true := by decide +kernel
private theorem c12 : ck 119 chunk12=true := by decide +kernel
private theorem c13 : ck 125 chunk13=true := by decide +kernel
private theorem c14 : ck 131 chunk14=true := by decide +kernel
private theorem c15 : ck 137 chunk15=true := by decide +kernel
private theorem c16 : ck 142 chunk16=true := by decide +kernel
private theorem c17 : ck 147 chunk17=true := by decide +kernel
private theorem c18 : ck 153 chunk18=true := by decide +kernel
private theorem c19 : ck 158 chunk19=true := by decide +kernel
private theorem c20 : ck 163 chunk20=true := by decide +kernel
private theorem c21 : ck 169 chunk21=true := by decide +kernel
private theorem c22 : ck 175 chunk22=true := by decide +kernel
private theorem c23 : ck 183 chunk23=true := by decide +kernel
private theorem c24 : ck 189 chunk24=true := by decide +kernel
private theorem c25 : ck 194 chunk25=true := by decide +kernel
private theorem c26 : ck 199 chunk26=true := by decide +kernel
private theorem c27 : ck 205 chunk27=true := by decide +kernel
private theorem c28 : ck 211 chunk28=true := by decide +kernel
private theorem c29 : ck 216 chunk29=true := by decide +kernel
private theorem c30 : ck 225 chunk30=true := by decide +kernel
private theorem c31 : ck 232 chunk31=true := by decide +kernel
private theorem c32 : ck 240 chunk32=true := by decide +kernel
private theorem c33 : ck 248 chunk33=true := by decide +kernel
private theorem c34 : ck 255 chunk34=true := by decide +kernel
private theorem c35 : ck 261 chunk35=true := by decide +kernel
private theorem c36 : ck 266 chunk36=true := by decide +kernel
private theorem c37 : ck 273 chunk37=true := by decide +kernel
private theorem c38 : ck 283 chunk38=true := by decide +kernel
private theorem c39 : ck 288 chunk39=true := by decide +kernel
private theorem c40 : ck 295 chunk40=true := by decide +kernel
private theorem c41 : ck 312 chunk41=true := by decide +kernel
private theorem c42 : ck 323 chunk42=true := by decide +kernel
private theorem c43 : ck 339 chunk43=true := by decide +kernel
private theorem c44 : ck 353 chunk44=true := by decide +kernel
private theorem c45 : ck 366 chunk45=true := by decide +kernel
private theorem c46 : ck 376 chunk46=true := by decide +kernel
private theorem c47 : ck 383 chunk47=true := by decide +kernel
private theorem c48 : ck 388 chunk48=true := by decide +kernel
private theorem c49 : ck 393 chunk49=true := by decide +kernel
private theorem c50 : ck 402 chunk50=true := by decide +kernel
private theorem c51 : ck 420 chunk51=true := by decide +kernel
private theorem c52 : ck 432 chunk52=true := by decide +kernel
private theorem c53 : ck 438 chunk53=true := by decide +kernel
private theorem c54 : ck 447 chunk54=true := by decide +kernel
private theorem c55 : ck 464 chunk55=true := by decide +kernel
private theorem c56 : ck 480 chunk56=true := by decide +kernel
private theorem c57 : ck 491 chunk57=true := by decide +kernel
private theorem c58 : ck 501 chunk58=true := by decide +kernel
private theorem c59 : ck 516 chunk59=true := by decide +kernel
private theorem c60 : ck 535 chunk60=true := by decide +kernel
private theorem c61 : ck 545 chunk61=true := by decide +kernel
private theorem c62 : ck 557 chunk62=true := by decide +kernel
private theorem c63 : ck 574 chunk63=true := by decide +kernel
private theorem c64 : ck 583 chunk64=true := by decide +kernel
private theorem c65 : ck 591 chunk65=true := by decide +kernel
private theorem c66 : ck 598 chunk66=true := by decide +kernel
private theorem c67 : ck 606 chunk67=true := by decide +kernel
private theorem c68 : ck 618 chunk68=true := by decide +kernel
private theorem c69 : ck 629 chunk69=true := by decide +kernel
private theorem c70 : ck 643 chunk70=true := by decide +kernel
private theorem c71 : ck 658 chunk71=true := by decide +kernel
private theorem c72 : ck 674 chunk72=true := by decide +kernel
private theorem c73 : ck 687 chunk73=true := by decide +kernel
private theorem c74 : ck 698 chunk74=true := by decide +kernel
private theorem c75 : ck 712 chunk75=true := by decide +kernel
private theorem c76 : ck 731 chunk76=true := by decide +kernel
private theorem c77 : ck 740 chunk77=true := by decide +kernel
private theorem c78 : ck 749 chunk78=true := by decide +kernel
private theorem c79 : ck 756 chunk79=true := by decide +kernel
private theorem c80 : ck 766 chunk80=true := by decide +kernel
private theorem c81 : ck 776 chunk81=true := by decide +kernel
private theorem c82 : ck 783 chunk82=true := by decide +kernel
private theorem c83 : ck 790 chunk83=true := by decide +kernel
private theorem c84 : ck 799 chunk84=true := by decide +kernel
private theorem c85 : ck 808 chunk85=true := by decide +kernel
private theorem c86 : ck 817 chunk86=true := by decide +kernel
private theorem c87 : ck 827 chunk87=true := by decide +kernel
private theorem c88 : ck 837 chunk88=true := by decide +kernel
private theorem c89 : ck 846 chunk89=true := by decide +kernel
private theorem c90 : ck 854 chunk90=true := by decide +kernel
private theorem c91 : ck 863 chunk91=true := by decide +kernel
private theorem c92 : ck 869 chunk92=true := by decide +kernel
private theorem c93 : ck 876 chunk93=true := by decide +kernel
private theorem c94 : ck 885 chunk94=true := by decide +kernel
private theorem c95 : ck 897 chunk95=true := by decide +kernel
private theorem c96 : ck 906 chunk96=true := by decide +kernel
private theorem c97 : ck 911 chunk97=true := by decide +kernel
private theorem c98 : ck 917 chunk98=true := by decide +kernel
private theorem c99 : ck 930 chunk99=true := by decide +kernel
private theorem c100 : ck 941 chunk100=true := by decide +kernel
private theorem c101 : ck 954 chunk101=true := by decide +kernel
private theorem c102 : ck 964 chunk102=true := by decide +kernel
private theorem c103 : ck 983 chunk103=true := by decide +kernel
private theorem c104 : ck 999 chunk104=true := by decide +kernel
private theorem c105 : ck 1018 chunk105=true := by decide +kernel
private theorem c106 : ck 1031 chunk106=true := by decide +kernel
private theorem c107 : ck 1038 chunk107=true := by decide +kernel
private theorem c108 : ck 1048 chunk108=true := by decide +kernel
private theorem c109 : ck 1061 chunk109=true := by decide +kernel
private theorem c110 : ck 1068 chunk110=true := by decide +kernel
private theorem c111 : ck 1080 chunk111=true := by decide +kernel
private theorem c112 : ck 1090 chunk112=true := by decide +kernel
private theorem c113 : ck 1105 chunk113=true := by decide +kernel
private theorem c114 : ck 1114 chunk114=true := by decide +kernel
private theorem c115 : ck 1126 chunk115=true := by decide +kernel
private theorem c116 : ck 1137 chunk116=true := by decide +kernel
private theorem c117 : ck 1145 chunk117=true := by decide +kernel
private theorem c118 : ck 1155 chunk118=true := by decide +kernel
private theorem c119 : ck 1161 chunk119=true := by decide +kernel
private theorem c120 : ck 1169 chunk120=true := by decide +kernel
private theorem c121 : ck 1179 chunk121=true := by decide +kernel
private theorem c122 : ck 1195 chunk122=true := by decide +kernel
private theorem c123 : ck 1207 chunk123=true := by decide +kernel
private theorem c124 : ck 1216 chunk124=true := by decide +kernel
private theorem c125 : ck 1230 chunk125=true := by decide +kernel
private theorem c126 : ck 1239 chunk126=true := by decide +kernel
private theorem c127 : ck 1254 chunk127=true := by decide +kernel
private theorem c128 : ck 1271 chunk128=true := by decide +kernel
private theorem c129 : ck 1286 chunk129=true := by decide +kernel
private theorem c130 : ck 1299 chunk130=true := by decide +kernel
private theorem c131 : ck 1312 chunk131=true := by decide +kernel
private theorem c132 : ck 1328 chunk132=true := by decide +kernel
private theorem c133 : ck 1340 chunk133=true := by decide +kernel
private theorem c134 : ck 1352 chunk134=true := by decide +kernel
private theorem c135 : ck 1365 chunk135=true := by decide +kernel
private theorem c136 : ck 1382 chunk136=true := by decide +kernel
private theorem c137 : ck 1398 chunk137=true := by decide +kernel
private theorem c138 : ck 1411 chunk138=true := by decide +kernel
private theorem c139 : ck 1420 chunk139=true := by decide +kernel
private theorem c140 : ck 1430 chunk140=true := by decide +kernel
private theorem c141 : ck 1444 chunk141=true := by decide +kernel
private theorem c142 : ck 1453 chunk142=true := by decide +kernel
private theorem c143 : ck 1462 chunk143=true := by decide +kernel
private theorem c144 : ck 1479 chunk144=true := by decide +kernel
private theorem c145 : ck 1491 chunk145=true := by decide +kernel
private theorem c146 : ck 1505 chunk146=true := by decide +kernel
private theorem c147 : ck 1516 chunk147=true := by decide +kernel
private theorem c148 : ck 1530 chunk148=true := by decide +kernel
private theorem c149 : ck 1544 chunk149=true := by decide +kernel
private theorem c150 : ck 1557 chunk150=true := by decide +kernel
private theorem c151 : ck 1570 chunk151=true := by decide +kernel
private theorem c152 : ck 1585 chunk152=true := by decide +kernel
private theorem c153 : ck 1602 chunk153=true := by decide +kernel
private theorem c154 : ck 1617 chunk154=true := by decide +kernel
private theorem c155 : ck 1632 chunk155=true := by decide +kernel
private theorem c156 : ck 1652 chunk156=true := by decide +kernel
private theorem c157 : ck 1672 chunk157=true := by decide +kernel
private theorem c158 : ck 1681 chunk158=true := by decide +kernel
private theorem c159 : ck 1691 chunk159=true := by decide +kernel
private theorem c160 : ck 1704 chunk160=true := by decide +kernel
private theorem c161 : ck 1716 chunk161=true := by decide +kernel
private theorem c162 : ck 1727 chunk162=true := by decide +kernel
private theorem c163 : ck 1735 chunk163=true := by decide +kernel
private theorem c164 : ck 1742 chunk164=true := by decide +kernel
private theorem c165 : ck 1753 chunk165=true := by decide +kernel
private theorem c166 : ck 1762 chunk166=true := by decide +kernel
private theorem c167 : ck 1770 chunk167=true := by decide +kernel
private theorem c168 : ck 1776 chunk168=true := by decide +kernel
private theorem c169 : ck 1783 chunk169=true := by decide +kernel
private theorem c170 : ck 1790 chunk170=true := by decide +kernel
private theorem c171 : ck 1798 chunk171=true := by decide +kernel
private theorem c172 : ck 1805 chunk172=true := by decide +kernel
private theorem c173 : ck 1812 chunk173=true := by decide +kernel
private theorem c174 : ck 1820 chunk174=true := by decide +kernel
private theorem c175 : ck 1826 chunk175=true := by decide +kernel
private theorem c176 : ck 1833 chunk176=true := by decide +kernel
private theorem c177 : ck 1839 chunk177=true := by decide +kernel
private theorem c178 : ck 1848 chunk178=true := by decide +kernel
private theorem c179 : ck 1856 chunk179=true := by decide +kernel
private theorem c180 : ck 1874 chunk180=true := by decide +kernel
private theorem c181 : ck 1892 chunk181=true := by decide +kernel
private theorem c182 : ck 1909 chunk182=true := by decide +kernel
private theorem c183 : ck 1929 chunk183=true := by decide +kernel
private theorem c184 : ck 1940 chunk184=true := by decide +kernel
private theorem c185 : ck 1957 chunk185=true := by decide +kernel
private theorem c186 : ck 1970 chunk186=true := by decide +kernel
private theorem c187 : ck 1984 chunk187=true := by decide +kernel
private theorem c188 : ck 1990 chunk188=true := by decide +kernel
private theorem c189 : ck 1994 chunk189=true := by decide +kernel
private theorem c190 : ck 2007 chunk190=true := by decide +kernel
private theorem c191 : ck 2013 chunk191=true := by decide +kernel
private theorem c192 : ck 2017 chunk192=true := by decide +kernel
private theorem c193 : ck 2021 chunk193=true := by decide +kernel
private theorem c194 : ck 2028 chunk194=true := by decide +kernel
private theorem c195 : ck 2044 chunk195=true := by decide +kernel
private theorem c196 : ck 2052 chunk196=true := by decide +kernel
private theorem c197 : ck 2057 chunk197=true := by decide +kernel
private theorem c198 : ck 2064 chunk198=true := by decide +kernel
private theorem c199 : ck 2071 chunk199=true := by decide +kernel
private theorem c200 : ck 2078 chunk200=true := by decide +kernel
private theorem c201 : ck 2087 chunk201=true := by decide +kernel
private theorem c202 : ck 2097 chunk202=true := by decide +kernel
private theorem c203 : ck 2102 chunk203=true := by decide +kernel
private theorem c204 : ck 2107 chunk204=true := by decide +kernel
private theorem c205 : ck 2111 chunk205=true := by decide +kernel
private theorem c206 : ck 2116 chunk206=true := by decide +kernel
private theorem c207 : ck 2121 chunk207=true := by decide +kernel
private theorem c208 : ck 2126 chunk208=true := by decide +kernel
private theorem c209 : ck 2132 chunk209=true := by decide +kernel
private theorem c210 : ck 2137 chunk210=true := by decide +kernel
private theorem c211 : ck 2142 chunk211=true := by decide +kernel
private theorem c212 : ck 2146 chunk212=true := by decide +kernel
private theorem c213 : ck 2150 chunk213=true := by decide +kernel
private theorem c214 : ck 2155 chunk214=true := by decide +kernel
private theorem c215 : ck 2160 chunk215=true := by decide +kernel
private theorem c216 : ck 2166 chunk216=true := by decide +kernel
private theorem c217 : ck 2172 chunk217=true := by decide +kernel
private theorem c218 : ck 2177 chunk218=true := by decide +kernel
private theorem c219 : ck 2184 chunk219=true := by decide +kernel
private theorem c220 : ck 2189 chunk220=true := by decide +kernel
private theorem c221 : ck 2193 chunk221=true := by decide +kernel
private theorem c222 : ck 2198 chunk222=true := by decide +kernel
private theorem c223 : ck 2202 chunk223=true := by decide +kernel
private theorem c224 : ck 2207 chunk224=true := by decide +kernel
private theorem c225 : ck 2212 chunk225=true := by decide +kernel
private theorem c226 : ck 2217 chunk226=true := by decide +kernel
private theorem c227 : ck 2224 chunk227=true := by decide +kernel
private theorem c228 : ck 2233 chunk228=true := by decide +kernel
private theorem c229 : ck 2243 chunk229=true := by decide +kernel
private theorem c230 : ck 2249 chunk230=true := by decide +kernel
private theorem c231 : ck 2255 chunk231=true := by decide +kernel
private theorem c232 : ck 2261 chunk232=true := by decide +kernel
private theorem c233 : ck 2266 chunk233=true := by decide +kernel
private theorem c234 : ck 2271 chunk234=true := by decide +kernel
private theorem c235 : ck 2276 chunk235=true := by decide +kernel
private theorem c236 : ck 2281 chunk236=true := by decide +kernel
private theorem c237 : ck 2286 chunk237=true := by decide +kernel
private theorem c238 : ck 2293 chunk238=true := by decide +kernel
private theorem c239 : ck 2301 chunk239=true := by decide +kernel
private theorem c240 : ck 2307 chunk240=true := by decide +kernel
private theorem c241 : ck 2317 chunk241=true := by decide +kernel
private theorem c242 : ck 2329 chunk242=true := by decide +kernel
private theorem c243 : ck 2338 chunk243=true := by decide +kernel
private theorem c244 : ck 2347 chunk244=true := by decide +kernel
private theorem c245 : ck 2353 chunk245=true := by decide +kernel
private theorem c246 : ck 2360 chunk246=true := by decide +kernel
private theorem c247 : ck 2370 chunk247=true := by decide +kernel
private theorem c248 : ck 2375 chunk248=true := by decide +kernel
private theorem c249 : ck 2381 chunk249=true := by decide +kernel
private theorem c250 : ck 2386 chunk250=true := by decide +kernel
private theorem c251 : ck 2392 chunk251=true := by decide +kernel
private theorem c252 : ck 2402 chunk252=true := by decide +kernel
private theorem c253 : ck 2409 chunk253=true := by decide +kernel
private theorem c254 : ck 2420 chunk254=true := by decide +kernel
private theorem c255 : ck 2429 chunk255=true := by decide +kernel
private theorem c256 : ck 2435 chunk256=true := by decide +kernel
private theorem c257 : ck 2449 chunk257=true := by decide +kernel
private theorem c258 : ck 2454 chunk258=true := by decide +kernel
private theorem c259 : ck 2463 chunk259=true := by decide +kernel
private theorem c260 : ck 2469 chunk260=true := by decide +kernel
private theorem c261 : ck 2474 chunk261=true := by decide +kernel
private theorem c262 : ck 2481 chunk262=true := by decide +kernel
private theorem c263 : ck 2487 chunk263=true := by decide +kernel
private theorem c264 : ck 2498 chunk264=true := by decide +kernel
private theorem c265 : ck 2506 chunk265=true := by decide +kernel
private theorem c266 : ck 2518 chunk266=true := by decide +kernel
private theorem c267 : ck 2523 chunk267=true := by decide +kernel
private theorem c268 : ck 2529 chunk268=true := by decide +kernel
private theorem c269 : ck 2537 chunk269=true := by decide +kernel
private theorem c270 : ck 2542 chunk270=true := by decide +kernel
private theorem c271 : ck 2548 chunk271=true := by decide +kernel
private theorem c272 : ck 2553 chunk272=true := by decide +kernel
private theorem c273 : ck 2560 chunk273=true := by decide +kernel
private theorem c274 : ck 2565 chunk274=true := by decide +kernel
private theorem c275 : ck 2571 chunk275=true := by decide +kernel
private theorem c276 : ck 2578 chunk276=true := by decide +kernel
private theorem c277 : ck 2586 chunk277=true := by decide +kernel
private theorem c278 : ck 2593 chunk278=true := by decide +kernel
private theorem c279 : ck 2599 chunk279=true := by decide +kernel
private theorem c280 : ck 2606 chunk280=true := by decide +kernel
private theorem c281 : ck 2613 chunk281=true := by decide +kernel
private theorem c282 : ck 2619 chunk282=true := by decide +kernel
private theorem c283 : ck 2626 chunk283=true := by decide +kernel
private theorem c284 : ck 2632 chunk284=true := by decide +kernel
private theorem c285 : ck 2638 chunk285=true := by decide +kernel
private theorem c286 : ck 2642 chunk286=true := by decide +kernel
private theorem c287 : ck 2648 chunk287=true := by decide +kernel
private theorem c288 : ck 2657 chunk288=true := by decide +kernel
private theorem c289 : ck 2665 chunk289=true := by decide +kernel
private theorem c290 : ck 2672 chunk290=true := by decide +kernel
private theorem c291 : ck 2679 chunk291=true := by decide +kernel
private theorem c292 : ck 2688 chunk292=true := by decide +kernel
private theorem c293 : ck 2697 chunk293=true := by decide +kernel
private theorem c294 : ck 2709 chunk294=true := by decide +kernel
private theorem c295 : ck 2719 chunk295=true := by decide +kernel
private theorem c296 : ck 2727 chunk296=true := by decide +kernel
private theorem c297 : ck 2733 chunk297=true := by decide +kernel
private theorem c298 : ck 2739 chunk298=true := by decide +kernel
private theorem c299 : ck 2745 chunk299=true := by decide +kernel
private theorem c300 : ck 2751 chunk300=true := by decide +kernel
private theorem c301 : ck 2757 chunk301=true := by decide +kernel
private theorem c302 : ck 2766 chunk302=true := by decide +kernel
private theorem c303 : ck 2772 chunk303=true := by decide +kernel
private theorem c304 : ck 2777 chunk304=true := by decide +kernel
private theorem c305 : ck 2783 chunk305=true := by decide +kernel
private theorem c306 : ck 2788 chunk306=true := by decide +kernel
private theorem c307 : ck 2793 chunk307=true := by decide +kernel
private theorem c308 : ck 2798 chunk308=true := by decide +kernel
private theorem c309 : ck 2805 chunk309=true := by decide +kernel
private theorem c310 : ck 2812 chunk310=true := by decide +kernel
private theorem c311 : ck 2818 chunk311=true := by decide +kernel
private theorem c312 : ck 2825 chunk312=true := by decide +kernel
private theorem c313 : ck 2830 chunk313=true := by decide +kernel
private theorem c314 : ck 2834 chunk314=true := by decide +kernel
private theorem c315 : ck 2839 chunk315=true := by decide +kernel
private theorem c316 : ck 2847 chunk316=true := by decide +kernel
private theorem c317 : ck 2856 chunk317=true := by decide +kernel
private theorem c318 : ck 2868 chunk318=true := by decide +kernel
private theorem c319 : ck 2876 chunk319=true := by decide +kernel
private theorem c320 : ck 2886 chunk320=true := by decide +kernel
private theorem c321 : ck 2897 chunk321=true := by decide +kernel
private theorem c322 : ck 2905 chunk322=true := by decide +kernel
private theorem c323 : ck 2912 chunk323=true := by decide +kernel
private theorem c324 : ck 2920 chunk324=true := by decide +kernel
private theorem c325 : ck 2927 chunk325=true := by decide +kernel
private theorem c326 : ck 2934 chunk326=true := by decide +kernel
private theorem c327 : ck 2944 chunk327=true := by decide +kernel
private theorem c328 : ck 2952 chunk328=true := by decide +kernel
private theorem c329 : ck 2961 chunk329=true := by decide +kernel
private theorem c330 : ck 2969 chunk330=true := by decide +kernel
private theorem c331 : ck 2978 chunk331=true := by decide +kernel
private theorem c332 : ck 2985 chunk332=true := by decide +kernel
private theorem c333 : ck 2992 chunk333=true := by decide +kernel
private theorem c334 : ck 3000 chunk334=true := by decide +kernel
private theorem c335 : ck 3008 chunk335=true := by decide +kernel
private theorem c336 : ck 3015 chunk336=true := by decide +kernel
private theorem c337 : ck 3022 chunk337=true := by decide +kernel
private theorem c338 : ck 3030 chunk338=true := by decide +kernel
private theorem c339 : ck 3037 chunk339=true := by decide +kernel
private theorem c340 : ck 3043 chunk340=true := by decide +kernel
private theorem c341 : ck 3048 chunk341=true := by decide +kernel
private theorem c342 : ck 3055 chunk342=true := by decide +kernel
private theorem c343 : ck 3063 chunk343=true := by decide +kernel
private theorem c344 : ck 3075 chunk344=true := by decide +kernel
private theorem c345 : ck 3085 chunk345=true := by decide +kernel
private theorem c346 : ck 3093 chunk346=true := by decide +kernel
private theorem c347 : ck 3103 chunk347=true := by decide +kernel
private theorem c348 : ck 3114 chunk348=true := by decide +kernel
private theorem c349 : ck 3124 chunk349=true := by decide +kernel
private theorem c350 : ck 3133 chunk350=true := by decide +kernel
private theorem c351 : ck 3149 chunk351=true := by decide +kernel
private theorem c352 : ck 3155 chunk352=true := by decide +kernel
private theorem c353 : ck 3162 chunk353=true := by decide +kernel
private theorem c354 : ck 3171 chunk354=true := by decide +kernel
private theorem c355 : ck 3178 chunk355=true := by decide +kernel
private theorem c356 : ck 3185 chunk356=true := by decide +kernel
private theorem c357 : ck 3193 chunk357=true := by decide +kernel
private theorem c358 : ck 3201 chunk358=true := by decide +kernel
private theorem c359 : ck 3209 chunk359=true := by decide +kernel
private theorem c360 : ck 3218 chunk360=true := by decide +kernel
private theorem c361 : ck 3225 chunk361=true := by decide +kernel
private theorem c362 : ck 3229 chunk362=true := by decide +kernel
private theorem c363 : ck 3234 chunk363=true := by decide +kernel
private theorem c364 : ck 3239 chunk364=true := by decide +kernel
private theorem c365 : ck 3242 chunk365=true := by decide +kernel
private theorem c366 : ck 3247 chunk366=true := by decide +kernel
private theorem c367 : ck 3251 chunk367=true := by decide +kernel
private theorem c368 : ck 3259 chunk368=true := by decide +kernel
private theorem c369 : ck 3264 chunk369=true := by decide +kernel
private theorem c370 : ck 3269 chunk370=true := by decide +kernel
private theorem c371 : ck 3275 chunk371=true := by decide +kernel
private theorem c372 : ck 3280 chunk372=true := by decide +kernel
private theorem c373 : ck 3286 chunk373=true := by decide +kernel
private theorem c374 : ck 3291 chunk374=true := by decide +kernel
private theorem c375 : ck 3295 chunk375=true := by decide +kernel
private theorem c376 : ck 3304 chunk376=true := by decide +kernel
private theorem c377 : ck 3314 chunk377=true := by decide +kernel
private theorem c378 : ck 3324 chunk378=true := by decide +kernel
private theorem c379 : ck 3336 chunk379=true := by decide +kernel
private theorem c380 : ck 3347 chunk380=true := by decide +kernel
private theorem c381 : ck 3357 chunk381=true := by decide +kernel
private theorem c382 : ck 3367 chunk382=true := by decide +kernel
private theorem c383 : ck 3373 chunk383=true := by decide +kernel
private theorem c384 : ck 3380 chunk384=true := by decide +kernel
private theorem c385 : ck 3388 chunk385=true := by decide +kernel
private theorem c386 : ck 3395 chunk386=true := by decide +kernel
private theorem c387 : ck 3400 chunk387=true := by decide +kernel
private theorem c388 : ck 3405 chunk388=true := by decide +kernel
private theorem c389 : ck 3410 chunk389=true := by decide +kernel
private theorem c390 : ck 3414 chunk390=true := by decide +kernel
private theorem c391 : ck 3419 chunk391=true := by decide +kernel
private theorem c392 : ck 3425 chunk392=true := by decide +kernel
private theorem c393 : ck 3430 chunk393=true := by decide +kernel
private theorem c394 : ck 3436 chunk394=true := by decide +kernel
private theorem c395 : ck 3440 chunk395=true := by decide +kernel
private theorem c396 : ck 3444 chunk396=true := by decide +kernel
private theorem c397 : ck 3448 chunk397=true := by decide +kernel
private theorem c398 : ck 3452 chunk398=true := by decide +kernel
private theorem c399 : ck 3456 chunk399=true := by decide +kernel
private theorem c400 : ck 3461 chunk400=true := by decide +kernel
private theorem c401 : ck 3466 chunk401=true := by decide +kernel
private theorem c402 : ck 3471 chunk402=true := by decide +kernel
private theorem c403 : ck 3477 chunk403=true := by decide +kernel
private theorem c404 : ck 3483 chunk404=true := by decide +kernel
private theorem c405 : ck 3488 chunk405=true := by decide +kernel
private theorem c406 : ck 3493 chunk406=true := by decide +kernel
private theorem c407 : ck 3497 chunk407=true := by decide +kernel
private theorem c408 : ck 3501 chunk408=true := by decide +kernel
private theorem c409 : ck 3505 chunk409=true := by decide +kernel
private theorem c410 : ck 3509 chunk410=true := by decide +kernel
private theorem c411 : ck 3515 chunk411=true := by decide +kernel
private theorem c412 : ck 3520 chunk412=true := by decide +kernel
private theorem c413 : ck 3525 chunk413=true := by decide +kernel
private theorem c414 : ck 3533 chunk414=true := by decide +kernel
private theorem c415 : ck 3541 chunk415=true := by decide +kernel
private theorem c416 : ck 3547 chunk416=true := by decide +kernel
private theorem c417 : ck 3553 chunk417=true := by decide +kernel
private theorem c418 : ck 3560 chunk418=true := by decide +kernel
private theorem c419 : ck 3565 chunk419=true := by decide +kernel
private theorem c420 : ck 3570 chunk420=true := by decide +kernel
private theorem c421 : ck 3577 chunk421=true := by decide +kernel
private theorem c422 : ck 3582 chunk422=true := by decide +kernel
private theorem c423 : ck 3587 chunk423=true := by decide +kernel
private theorem c424 : ck 3592 chunk424=true := by decide +kernel
private theorem c425 : ck 3598 chunk425=true := by decide +kernel
private theorem c426 : ck 3604 chunk426=true := by decide +kernel
private theorem c427 : ck 3611 chunk427=true := by decide +kernel
private theorem c428 : ck 3620 chunk428=true := by decide +kernel
private theorem c429 : ck 3627 chunk429=true := by decide +kernel
private theorem c430 : ck 3635 chunk430=true := by decide +kernel
private theorem c431 : ck 3646 chunk431=true := by decide +kernel
private theorem c432 : ck 3652 chunk432=true := by decide +kernel
private theorem c433 : ck 3659 chunk433=true := by decide +kernel
private theorem c434 : ck 3665 chunk434=true := by decide +kernel
private theorem c435 : ck 3672 chunk435=true := by decide +kernel
private theorem c436 : ck 3678 chunk436=true := by decide +kernel
private theorem c437 : ck 3687 chunk437=true := by decide +kernel
private theorem c438 : ck 3694 chunk438=true := by decide +kernel
private theorem c439 : ck 3700 chunk439=true := by decide +kernel
private theorem c440 : ck 3707 chunk440=true := by decide +kernel
private theorem c441 : ck 3714 chunk441=true := by decide +kernel
private theorem c442 : ck 3722 chunk442=true := by decide +kernel
private theorem c443 : ck 3728 chunk443=true := by decide +kernel
private theorem c444 : ck 3736 chunk444=true := by decide +kernel
private theorem c445 : ck 3743 chunk445=true := by decide +kernel
private theorem c446 : ck 3752 chunk446=true := by decide +kernel
private theorem c447 : ck 3757 chunk447=true := by decide +kernel
private theorem c448 : ck 3763 chunk448=true := by decide +kernel
private theorem c449 : ck 3771 chunk449=true := by decide +kernel
private theorem c450 : ck 3781 chunk450=true := by decide +kernel
private theorem c451 : ck 3786 chunk451=true := by decide +kernel
private theorem c452 : ck 3791 chunk452=true := by decide +kernel
private theorem c453 : ck 3798 chunk453=true := by decide +kernel
private theorem c454 : ck 3804 chunk454=true := by decide +kernel
private theorem c455 : ck 3812 chunk455=true := by decide +kernel
private theorem c456 : ck 3820 chunk456=true := by decide +kernel
private theorem c457 : ck 3827 chunk457=true := by decide +kernel
private theorem c458 : ck 3833 chunk458=true := by decide +kernel
private theorem c459 : ck 3838 chunk459=true := by decide +kernel
private theorem c460 : ck 3844 chunk460=true := by decide +kernel
private theorem c461 : ck 3849 chunk461=true := by decide +kernel
private theorem c462 : ck 3854 chunk462=true := by decide +kernel
private theorem c463 : ck 3862 chunk463=true := by decide +kernel
private theorem c464 : ck 3867 chunk464=true := by decide +kernel
private theorem c465 : ck 3873 chunk465=true := by decide +kernel
private theorem c466 : ck 3880 chunk466=true := by decide +kernel
private theorem c467 : ck 3885 chunk467=true := by decide +kernel
private theorem c468 : ck 3891 chunk468=true := by decide +kernel
private theorem c469 : ck 3898 chunk469=true := by decide +kernel
private theorem c470 : ck 3904 chunk470=true := by decide +kernel
private theorem c471 : ck 3909 chunk471=true := by decide +kernel
private theorem c472 : ck 3915 chunk472=true := by decide +kernel
private theorem c473 : ck 3921 chunk473=true := by decide +kernel
private theorem c474 : ck 3927 chunk474=true := by decide +kernel
private theorem c475 : ck 3932 chunk475=true := by decide +kernel
private theorem c476 : ck 3939 chunk476=true := by decide +kernel
private theorem c477 : ck 3947 chunk477=true := by decide +kernel
private theorem c478 : ck 3952 chunk478=true := by decide +kernel
private theorem c479 : ck 3960 chunk479=true := by decide +kernel
private theorem c480 : ck 3967 chunk480=true := by decide +kernel
private theorem c481 : ck 3973 chunk481=true := by decide +kernel
private theorem c482 : ck 3979 chunk482=true := by decide +kernel
private theorem c483 : ck 3987 chunk483=true := by decide +kernel
private theorem c484 : ck 3994 chunk484=true := by decide +kernel
private theorem c485 : ck 4002 chunk485=true := by decide +kernel
private theorem c486 : ck 4009 chunk486=true := by decide +kernel
private theorem c487 : ck 4014 chunk487=true := by decide +kernel
private theorem c488 : ck 4022 chunk488=true := by decide +kernel
private theorem c489 : ck 4028 chunk489=true := by decide +kernel
private theorem c490 : ck 4035 chunk490=true := by decide +kernel
private theorem c491 : ck 4043 chunk491=true := by decide +kernel
private theorem c492 : ck 4053 chunk492=true := by decide +kernel
private theorem c493 : ck 4060 chunk493=true := by decide +kernel
private theorem c494 : ck 4068 chunk494=true := by decide +kernel
private theorem c495 : ck 4078 chunk495=true := by decide +kernel
private theorem c496 : ck 4085 chunk496=true := by decide +kernel
private theorem c497 : ck 4091 chunk497=true := by decide +kernel
private theorem c498 : ck 4098 chunk498=true := by decide +kernel
private theorem c499 : ck 4105 chunk499=true := by decide +kernel
private theorem c500 : ck 4111 chunk500=true := by decide +kernel
private theorem c501 : ck 4116 chunk501=true := by decide +kernel
private theorem c502 : ck 4124 chunk502=true := by decide +kernel
private theorem c503 : ck 4130 chunk503=true := by decide +kernel
private theorem c504 : ck 4137 chunk504=true := by decide +kernel
private theorem c505 : ck 4143 chunk505=true := by decide +kernel
private theorem c506 : ck 4152 chunk506=true := by decide +kernel
private theorem c507 : ck 4159 chunk507=true := by decide +kernel
private theorem c508 : ck 4167 chunk508=true := by decide +kernel
private theorem c509 : ck 4176 chunk509=true := by decide +kernel
private theorem c510 : ck 4185 chunk510=true := by decide +kernel
private theorem c511 : ck 4191 chunk511=true := by decide +kernel
private theorem c512 : ck 4197 chunk512=true := by decide +kernel
private theorem c513 : ck 4202 chunk513=true := by decide +kernel
private theorem c514 : ck 4209 chunk514=true := by decide +kernel
private theorem c515 : ck 4217 chunk515=true := by decide +kernel
private theorem c516 : ck 4223 chunk516=true := by decide +kernel
private theorem c517 : ck 4229 chunk517=true := by decide +kernel
private theorem c518 : ck 4233 chunk518=true := by decide +kernel
private theorem c519 : ck 4237 chunk519=true := by decide +kernel
private theorem c520 : ck 4240 chunk520=true := by decide +kernel
private theorem c521 : ck 4245 chunk521=true := by decide +kernel
private theorem c522 : ck 4250 chunk522=true := by decide +kernel
private theorem c523 : ck 4256 chunk523=true := by decide +kernel
private theorem c524 : ck 4261 chunk524=true := by decide +kernel
private theorem c525 : ck 4265 chunk525=true := by decide +kernel
private theorem c526 : ck 4269 chunk526=true := by decide +kernel
private theorem c527 : ck 4274 chunk527=true := by decide +kernel
private theorem c528 : ck 4280 chunk528=true := by decide +kernel
private theorem c529 : ck 4286 chunk529=true := by decide +kernel
private theorem c530 : ck 4295 chunk530=true := by decide +kernel
private theorem c531 : ck 4302 chunk531=true := by decide +kernel
private theorem c532 : ck 4311 chunk532=true := by decide +kernel
private theorem c533 : ck 4319 chunk533=true := by decide +kernel
private theorem c534 : ck 4328 chunk534=true := by decide +kernel
private theorem c535 : ck 4335 chunk535=true := by decide +kernel
private theorem c536 : ck 4341 chunk536=true := by decide +kernel
private theorem c537 : ck 4346 chunk537=true := by decide +kernel
private theorem c538 : ck 4352 chunk538=true := by decide +kernel
private theorem c539 : ck 4358 chunk539=true := by decide +kernel
private theorem c540 : ck 4362 chunk540=true := by decide +kernel
private theorem c541 : ck 4367 chunk541=true := by decide +kernel
private theorem c542 : ck 4372 chunk542=true := by decide +kernel
private theorem c543 : ck 4377 chunk543=true := by decide +kernel
private theorem c544 : ck 4381 chunk544=true := by decide +kernel
private theorem c545 : ck 4385 chunk545=true := by decide +kernel
private theorem c546 : ck 4390 chunk546=true := by decide +kernel
private theorem c547 : ck 4394 chunk547=true := by decide +kernel
private theorem c548 : ck 4399 chunk548=true := by decide +kernel
private theorem c549 : ck 4404 chunk549=true := by decide +kernel
private theorem c550 : ck 4409 chunk550=true := by decide +kernel
private theorem c551 : ck 4415 chunk551=true := by decide +kernel
private theorem c552 : ck 4422 chunk552=true := by decide +kernel
private theorem c553 : ck 4430 chunk553=true := by decide +kernel
private theorem c554 : ck 4435 chunk554=true := by decide +kernel
private theorem c555 : ck 4440 chunk555=true := by decide +kernel
private theorem c556 : ck 4445 chunk556=true := by decide +kernel
private theorem c557 : ck 4451 chunk557=true := by decide +kernel
private theorem c558 : ck 4459 chunk558=true := by decide +kernel
private theorem c559 : ck 4470 chunk559=true := by decide +kernel
private theorem c560 : ck 4477 chunk560=true := by decide +kernel
private theorem c561 : ck 4482 chunk561=true := by decide +kernel
private theorem c562 : ck 4489 chunk562=true := by decide +kernel
private theorem c563 : ck 4498 chunk563=true := by decide +kernel
private theorem c564 : ck 4505 chunk564=true := by decide +kernel
private theorem c565 : ck 4511 chunk565=true := by decide +kernel
private theorem c566 : ck 4517 chunk566=true := by decide +kernel
private theorem c567 : ck 4523 chunk567=true := by decide +kernel
private theorem c568 : ck 4528 chunk568=true := by decide +kernel
private theorem c569 : ck 4533 chunk569=true := by decide +kernel
private theorem c570 : ck 4539 chunk570=true := by decide +kernel
private theorem c571 : ck 4548 chunk571=true := by decide +kernel
private theorem c572 : ck 4554 chunk572=true := by decide +kernel
private theorem c573 : ck 4561 chunk573=true := by decide +kernel
private theorem c574 : ck 4567 chunk574=true := by decide +kernel
private theorem c575 : ck 4574 chunk575=true := by decide +kernel
private theorem c576 : ck 4580 chunk576=true := by decide +kernel
private theorem c577 : ck 4586 chunk577=true := by decide +kernel
private theorem c578 : ck 4593 chunk578=true := by decide +kernel
private theorem c579 : ck 4599 chunk579=true := by decide +kernel
private theorem c580 : ck 4604 chunk580=true := by decide +kernel
private theorem c581 : ck 4611 chunk581=true := by decide +kernel
private theorem c582 : ck 4616 chunk582=true := by decide +kernel
private theorem c583 : ck 4623 chunk583=true := by decide +kernel
private theorem c584 : ck 4629 chunk584=true := by decide +kernel
private theorem c585 : ck 4637 chunk585=true := by decide +kernel
private theorem c586 : ck 4645 chunk586=true := by decide +kernel
private theorem c587 : ck 4652 chunk587=true := by decide +kernel
private theorem c588 : ck 4660 chunk588=true := by decide +kernel
private theorem c589 : ck 4666 chunk589=true := by decide +kernel
private theorem c590 : ck 4674 chunk590=true := by decide +kernel
private theorem c591 : ck 4680 chunk591=true := by decide +kernel
private theorem c592 : ck 4688 chunk592=true := by decide +kernel
private theorem c593 : ck 4695 chunk593=true := by decide +kernel
private theorem c594 : ck 4701 chunk594=true := by decide +kernel
private theorem c595 : ck 4708 chunk595=true := by decide +kernel
private theorem c596 : ck 4715 chunk596=true := by decide +kernel
private theorem c597 : ck 4723 chunk597=true := by decide +kernel
private theorem c598 : ck 4732 chunk598=true := by decide +kernel
private theorem c599 : ck 4740 chunk599=true := by decide +kernel
private theorem c600 : ck 4748 chunk600=true := by decide +kernel
private theorem c601 : ck 4755 chunk601=true := by decide +kernel
private theorem c602 : ck 4761 chunk602=true := by decide +kernel
private theorem c603 : ck 4764 chunk603=true := by decide +kernel
private theorem c604 : ck 4768 chunk604=true := by decide +kernel
private theorem c605 : ck 4773 chunk605=true := by decide +kernel
private theorem c606 : ck 4777 chunk606=true := by decide +kernel
private theorem c607 : ck 4781 chunk607=true := by decide +kernel
private theorem c608 : ck 4788 chunk608=true := by decide +kernel
private theorem c609 : ck 4794 chunk609=true := by decide +kernel
private theorem c610 : ck 4804 chunk610=true := by decide +kernel
private theorem c611 : ck 4811 chunk611=true := by decide +kernel
private theorem c612 : ck 4816 chunk612=true := by decide +kernel
private theorem c613 : ck 4821 chunk613=true := by decide +kernel
private theorem c614 : ck 4826 chunk614=true := by decide +kernel
private theorem c615 : ck 4832 chunk615=true := by decide +kernel
private theorem c616 : ck 4838 chunk616=true := by decide +kernel
private theorem c617 : ck 4843 chunk617=true := by decide +kernel
private theorem c618 : ck 4848 chunk618=true := by decide +kernel
private theorem c619 : ck 4854 chunk619=true := by decide +kernel
private theorem c620 : ck 4860 chunk620=true := by decide +kernel

end Quick

namespace Quick
open Row314CompFiveData
open Data (targets states)
open Modulus (modulus modulus_divides)
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
private theorem partOK0 : go 0 Row314CompFiveGraph.part0.get := (ag (a:=119) (ag (a:=90) (ag (a:=52) (ag (a:=20) (cg c0) (ag (a:=18) (cg c1) (cg c2))) (ag (a:=11) (cg c3) (ag (a:=15) (cg c4) (cg c5)))) (ag (a:=14) (ag (a:=4) (cg c6) (ag (a:=5) (cg c7) (cg c8))) (ag (a:=4) (cg c9) (ag (a:=5) (cg c10) (cg c11))))) (ag (a:=34) (ag (a:=18) (ag (a:=6) (cg c12) (ag (a:=6) (cg c13) (cg c14))) (ag (a:=5) (cg c15) (ag (a:=5) (cg c16) (cg c17)))) (ag (a:=16) (ag (a:=5) (cg c18) (ag (a:=5) (cg c19) (cg c20))) (ag (a:=6) (cg c21) (ag (a:=8) (cg c22) (cg c23))))))
private theorem partOK1 : go 189 Row314CompFiveGraph.part1.get := (ag (a:=77) (ag (a:=36) (ag (a:=16) (ag (a:=5) (cg c24) (ag (a:=5) (cg c25) (cg c26))) (ag (a:=6) (cg c27) (ag (a:=5) (cg c28) (cg c29)))) (ag (a:=23) (ag (a:=7) (cg c30) (ag (a:=8) (cg c31) (cg c32))) (ag (a:=7) (cg c33) (ag (a:=6) (cg c34) (cg c35))))) (ag (a:=57) (ag (a:=22) (ag (a:=7) (cg c36) (ag (a:=10) (cg c37) (cg c38))) (ag (a:=7) (cg c39) (ag (a:=17) (cg c40) (cg c41)))) (ag (a:=43) (ag (a:=16) (cg c42) (ag (a:=14) (cg c43) (cg c44))) (ag (a:=10) (cg c45) (ag (a:=7) (cg c46) (cg c47))))))
private theorem partOK2 : go 388 Row314CompFiveGraph.part2.get := (ag (a:=147) (ag (a:=59) (ag (a:=32) (ag (a:=5) (cg c48) (ag (a:=9) (cg c49) (cg c50))) (ag (a:=12) (cg c51) (ag (a:=6) (cg c52) (cg c53)))) (ag (a:=44) (ag (a:=17) (cg c54) (ag (a:=16) (cg c55) (cg c56))) (ag (a:=10) (cg c57) (ag (a:=15) (cg c58) (cg c59))))) (ag (a:=63) (ag (a:=39) (ag (a:=10) (cg c60) (ag (a:=12) (cg c61) (cg c62))) (ag (a:=9) (cg c63) (ag (a:=8) (cg c64) (cg c65)))) (ag (a:=31) (ag (a:=8) (cg c66) (ag (a:=12) (cg c67) (cg c68))) (ag (a:=14) (cg c69) (ag (a:=15) (cg c70) (cg c71))))))
private theorem partOK3 : go 674 Row314CompFiveGraph.part3.get := (ag (a:=125) (ag (a:=75) (ag (a:=38) (ag (a:=13) (cg c72) (ag (a:=11) (cg c73) (cg c74))) (ag (a:=19) (cg c75) (ag (a:=9) (cg c76) (cg c77)))) (ag (a:=27) (ag (a:=7) (cg c78) (ag (a:=10) (cg c79) (cg c80))) (ag (a:=7) (cg c81) (ag (a:=7) (cg c82) (cg c83))))) (ag (a:=55) (ag (a:=28) (ag (a:=9) (cg c84) (ag (a:=9) (cg c85) (cg c86))) (ag (a:=10) (cg c87) (ag (a:=9) (cg c88) (cg c89)))) (ag (a:=22) (ag (a:=9) (cg c90) (ag (a:=6) (cg c91) (cg c92))) (ag (a:=9) (cg c93) (ag (a:=12) (cg c94) (cg c95))))))
private theorem partOK4 : go 906 Row314CompFiveGraph.part4.get := (ag (a:=142) (ag (a:=58) (ag (a:=24) (ag (a:=5) (cg c96) (ag (a:=6) (cg c97) (cg c98))) (ag (a:=11) (cg c99) (ag (a:=13) (cg c100) (cg c101)))) (ag (a:=54) (ag (a:=19) (cg c102) (ag (a:=16) (cg c103) (cg c104))) (ag (a:=13) (cg c105) (ag (a:=7) (cg c106) (cg c107))))) (ag (a:=66) (ag (a:=32) (ag (a:=13) (cg c108) (ag (a:=7) (cg c109) (cg c110))) (ag (a:=10) (cg c111) (ag (a:=15) (cg c112) (cg c113)))) (ag (a:=31) (ag (a:=12) (cg c114) (ag (a:=11) (cg c115) (cg c116))) (ag (a:=10) (cg c117) (ag (a:=6) (cg c118) (cg c119))))))
private theorem partOK5 : go 1169 Row314CompFiveGraph.part5.get := (ag (a:=159) (ag (a:=70) (ag (a:=38) (ag (a:=10) (cg c120) (ag (a:=16) (cg c121) (cg c122))) (ag (a:=9) (cg c123) (ag (a:=14) (cg c124) (cg c125)))) (ag (a:=47) (ag (a:=15) (cg c126) (ag (a:=17) (cg c127) (cg c128))) (ag (a:=13) (cg c129) (ag (a:=13) (cg c130) (cg c131))))) (ag (a:=83) (ag (a:=37) (ag (a:=12) (cg c132) (ag (a:=12) (cg c133) (cg c134))) (ag (a:=17) (cg c135) (ag (a:=16) (cg c136) (cg c137)))) (ag (a:=33) (ag (a:=9) (cg c138) (ag (a:=10) (cg c139) (cg c140))) (ag (a:=9) (cg c141) (ag (a:=9) (cg c142) (cg c143))))))
private theorem partOK6 : go 1479 Row314CompFiveGraph.part6.get := (ag (a:=173) (ag (a:=78) (ag (a:=37) (ag (a:=12) (cg c144) (ag (a:=14) (cg c145) (cg c146))) (ag (a:=14) (cg c147) (ag (a:=14) (cg c148) (cg c149)))) (ag (a:=45) (ag (a:=13) (cg c150) (ag (a:=15) (cg c151) (cg c152))) (ag (a:=15) (cg c153) (ag (a:=15) (cg c154) (cg c155))))) (ag (a:=75) (ag (a:=39) (ag (a:=20) (cg c156) (ag (a:=9) (cg c157) (cg c158))) (ag (a:=13) (cg c159) (ag (a:=12) (cg c160) (cg c161)))) (ag (a:=26) (ag (a:=8) (cg c162) (ag (a:=7) (cg c163) (cg c164))) (ag (a:=9) (cg c165) (ag (a:=8) (cg c166) (cg c167))))))
private theorem partOK7 : go 1776 Row314CompFiveGraph.part7.get := (ag (a:=98) (ag (a:=44) (ag (a:=22) (ag (a:=7) (cg c168) (ag (a:=7) (cg c169) (cg c170))) (ag (a:=7) (cg c171) (ag (a:=7) (cg c172) (cg c173)))) (ag (a:=19) (ag (a:=6) (cg c174) (ag (a:=7) (cg c175) (cg c176))) (ag (a:=9) (cg c177) (ag (a:=8) (cg c178) (cg c179))))) (ag (a:=96) (ag (a:=55) (ag (a:=18) (cg c180) (ag (a:=17) (cg c181) (cg c182))) (ag (a:=11) (cg c183) (ag (a:=17) (cg c184) (cg c185)))) (ag (a:=24) (ag (a:=14) (cg c186) (ag (a:=6) (cg c187) (cg c188))) (ag (a:=13) (cg c189) (ag (a:=6) (cg c190) (cg c191))))))
private theorem partOK8 : go 2017 Row314CompFiveGraph.part8.get := (ag (a:=90) (ag (a:=47) (ag (a:=27) (ag (a:=4) (cg c192) (ag (a:=7) (cg c193) (cg c194))) (ag (a:=8) (cg c195) (ag (a:=5) (cg c196) (cg c197)))) (ag (a:=23) (ag (a:=7) (cg c198) (ag (a:=7) (cg c199) (cg c200))) (ag (a:=10) (cg c201) (ag (a:=5) (cg c202) (cg c203))))) (ag (a:=30) (ag (a:=14) (ag (a:=4) (cg c204) (ag (a:=5) (cg c205) (cg c206))) (ag (a:=5) (cg c207) (ag (a:=6) (cg c208) (cg c209)))) (ag (a:=13) (ag (a:=5) (cg c210) (ag (a:=4) (cg c211) (cg c212))) (ag (a:=5) (cg c213) (ag (a:=5) (cg c214) (cg c215))))))
private theorem partOK9 : go 2166 Row314CompFiveGraph.part9.get := (ag (a:=67) (ag (a:=32) (ag (a:=18) (ag (a:=6) (cg c216) (ag (a:=5) (cg c217) (cg c218))) (ag (a:=5) (cg c219) (ag (a:=4) (cg c220) (cg c221)))) (ag (a:=14) (ag (a:=4) (cg c222) (ag (a:=5) (cg c223) (cg c224))) (ag (a:=5) (cg c225) (ag (a:=7) (cg c226) (cg c227))))) (ag (a:=38) (ag (a:=22) (ag (a:=10) (cg c228) (ag (a:=6) (cg c229) (cg c230))) (ag (a:=6) (cg c231) (ag (a:=5) (cg c232) (cg c233)))) (ag (a:=15) (ag (a:=5) (cg c234) (ag (a:=5) (cg c235) (cg c236))) (ag (a:=7) (cg c237) (ag (a:=8) (cg c238) (cg c239))))))
private theorem partOK10 : go 2307 Row314CompFiveGraph.part10.get := (ag (a:=95) (ag (a:=53) (ag (a:=31) (ag (a:=10) (cg c240) (ag (a:=12) (cg c241) (cg c242))) (ag (a:=9) (cg c243) (ag (a:=6) (cg c244) (cg c245)))) (ag (a:=21) (ag (a:=10) (cg c246) (ag (a:=5) (cg c247) (cg c248))) (ag (a:=5) (cg c249) (ag (a:=6) (cg c250) (cg c251))))) (ag (a:=52) (ag (a:=27) (ag (a:=7) (cg c252) (ag (a:=11) (cg c253) (cg c254))) (ag (a:=6) (cg c255) (ag (a:=14) (cg c256) (cg c257)))) (ag (a:=20) (ag (a:=9) (cg c258) (ag (a:=6) (cg c259) (cg c260))) (ag (a:=7) (cg c261) (ag (a:=6) (cg c262) (cg c263))))))
private theorem partOK11 : go 2498 Row314CompFiveGraph.part11.get := (ag (a:=80) (ag (a:=44) (ag (a:=25) (ag (a:=8) (cg c264) (ag (a:=12) (cg c265) (cg c266))) (ag (a:=6) (cg c267) (ag (a:=8) (cg c268) (cg c269)))) (ag (a:=18) (ag (a:=6) (cg c270) (ag (a:=5) (cg c271) (cg c272))) (ag (a:=5) (cg c273) (ag (a:=6) (cg c274) (cg c275))))) (ag (a:=41) (ag (a:=21) (ag (a:=8) (cg c276) (ag (a:=7) (cg c277) (cg c278))) (ag (a:=7) (cg c279) (ag (a:=7) (cg c280) (cg c281)))) (ag (a:=19) (ag (a:=7) (cg c282) (ag (a:=6) (cg c283) (cg c284))) (ag (a:=4) (cg c285) (ag (a:=6) (cg c286) (cg c287))))))
private theorem partOK12 : go 2657 Row314CompFiveGraph.part12.get := (ag (a:=94) (ag (a:=52) (ag (a:=22) (ag (a:=8) (cg c288) (ag (a:=7) (cg c289) (cg c290))) (ag (a:=9) (cg c291) (ag (a:=9) (cg c292) (cg c293)))) (ag (a:=24) (ag (a:=10) (cg c294) (ag (a:=8) (cg c295) (cg c296))) (ag (a:=6) (cg c297) (ag (a:=6) (cg c298) (cg c299))))) (ag (a:=37) (ag (a:=21) (ag (a:=6) (cg c300) (ag (a:=9) (cg c301) (cg c302))) (ag (a:=5) (cg c303) (ag (a:=6) (cg c304) (cg c305)))) (ag (a:=17) (ag (a:=5) (cg c306) (ag (a:=5) (cg c307) (cg c308))) (ag (a:=7) (cg c309) (ag (a:=6) (cg c310) (cg c311))))))
private theorem partOK13 : go 2825 Row314CompFiveGraph.part13.get := (ag (a:=95) (ag (a:=43) (ag (a:=14) (ag (a:=5) (cg c312) (ag (a:=4) (cg c313) (cg c314))) (ag (a:=8) (cg c315) (ag (a:=9) (cg c316) (cg c317)))) (ag (a:=29) (ag (a:=8) (cg c318) (ag (a:=10) (cg c319) (cg c320))) (ag (a:=8) (cg c321) (ag (a:=7) (cg c322) (cg c323))))) (ag (a:=49) (ag (a:=24) (ag (a:=7) (cg c324) (ag (a:=7) (cg c325) (cg c326))) (ag (a:=8) (cg c327) (ag (a:=9) (cg c328) (cg c329)))) (ag (a:=23) (ag (a:=9) (cg c330) (ag (a:=7) (cg c331) (cg c332))) (ag (a:=8) (cg c333) (ag (a:=8) (cg c334) (cg c335))))))
private theorem partOK14 : go 3015 Row314CompFiveGraph.part14.get := (ag (a:=99) (ag (a:=40) (ag (a:=22) (ag (a:=7) (cg c336) (ag (a:=8) (cg c337) (cg c338))) (ag (a:=6) (cg c339) (ag (a:=5) (cg c340) (cg c341)))) (ag (a:=30) (ag (a:=8) (cg c342) (ag (a:=12) (cg c343) (cg c344))) (ag (a:=8) (cg c345) (ag (a:=10) (cg c346) (cg c347))))) (ag (a:=57) (ag (a:=35) (ag (a:=10) (cg c348) (ag (a:=9) (cg c349) (cg c350))) (ag (a:=6) (cg c351) (ag (a:=7) (cg c352) (cg c353)))) (ag (a:=22) (ag (a:=7) (cg c354) (ag (a:=7) (cg c355) (cg c356))) (ag (a:=8) (cg c357) (ag (a:=8) (cg c358) (cg c359))))))
private theorem partOK15 : go 3218 Row314CompFiveGraph.part15.get := (ag (a:=62) (ag (a:=29) (ag (a:=16) (ag (a:=7) (cg c360) (ag (a:=4) (cg c361) (cg c362))) (ag (a:=5) (cg c363) (ag (a:=3) (cg c364) (cg c365)))) (ag (a:=17) (ag (a:=4) (cg c366) (ag (a:=8) (cg c367) (cg c368))) (ag (a:=5) (cg c369) (ag (a:=6) (cg c370) (cg c371))))) (ag (a:=44) (ag (a:=15) (ag (a:=6) (cg c372) (ag (a:=5) (cg c373) (cg c374))) (ag (a:=9) (cg c375) (ag (a:=10) (cg c376) (cg c377)))) (ag (a:=33) (ag (a:=12) (cg c378) (ag (a:=11) (cg c379) (cg c380))) (ag (a:=10) (cg c381) (ag (a:=6) (cg c382) (cg c383))))))
private theorem partOK16 : go 3380 Row314CompFiveGraph.part16.get := (ag (a:=64) (ag (a:=34) (ag (a:=20) (ag (a:=8) (cg c384) (ag (a:=7) (cg c385) (cg c386))) (ag (a:=5) (cg c387) (ag (a:=5) (cg c388) (cg c389)))) (ag (a:=16) (ag (a:=5) (cg c390) (ag (a:=6) (cg c391) (cg c392))) (ag (a:=6) (cg c393) (ag (a:=4) (cg c394) (cg c395))))) (ag (a:=27) (ag (a:=12) (ag (a:=4) (cg c396) (ag (a:=4) (cg c397) (cg c398))) (ag (a:=5) (cg c399) (ag (a:=5) (cg c400) (cg c401)))) (ag (a:=17) (ag (a:=6) (cg c402) (ag (a:=6) (cg c403) (cg c404))) (ag (a:=5) (cg c405) (ag (a:=4) (cg c406) (cg c407))))))
private theorem partOK17 : go 3501 Row314CompFiveGraph.part17.get := (ag (a:=69) (ag (a:=32) (ag (a:=14) (ag (a:=4) (cg c408) (ag (a:=4) (cg c409) (cg c410))) (ag (a:=5) (cg c411) (ag (a:=5) (cg c412) (cg c413)))) (ag (a:=20) (ag (a:=8) (cg c414) (ag (a:=6) (cg c415) (cg c416))) (ag (a:=7) (cg c417) (ag (a:=5) (cg c418) (cg c419))))) (ag (a:=34) (ag (a:=17) (ag (a:=7) (cg c420) (ag (a:=5) (cg c421) (cg c422))) (ag (a:=5) (cg c423) (ag (a:=6) (cg c424) (cg c425)))) (ag (a:=23) (ag (a:=7) (cg c426) (ag (a:=9) (cg c427) (cg c428))) (ag (a:=8) (cg c429) (ag (a:=11) (cg c430) (cg c431))))))
private theorem partOK18 : go 3652 Row314CompFiveGraph.part18.get := (ag (a:=84) (ag (a:=42) (ag (a:=20) (ag (a:=7) (cg c432) (ag (a:=6) (cg c433) (cg c434))) (ag (a:=6) (cg c435) (ag (a:=9) (cg c436) (cg c437)))) (ag (a:=20) (ag (a:=6) (cg c438) (ag (a:=7) (cg c439) (cg c440))) (ag (a:=8) (cg c441) (ag (a:=6) (cg c442) (cg c443))))) (ag (a:=45) (ag (a:=21) (ag (a:=7) (cg c444) (ag (a:=9) (cg c445) (cg c446))) (ag (a:=6) (cg c447) (ag (a:=8) (cg c448) (cg c449)))) (ag (a:=17) (ag (a:=5) (cg c450) (ag (a:=5) (cg c451) (cg c452))) (ag (a:=6) (cg c453) (ag (a:=8) (cg c454) (cg c455))))))
private theorem partOK19 : go 3820 Row314CompFiveGraph.part19.get := (ag (a:=71) (ag (a:=34) (ag (a:=18) (ag (a:=7) (cg c456) (ag (a:=6) (cg c457) (cg c458))) (ag (a:=6) (cg c459) (ag (a:=5) (cg c460) (cg c461)))) (ag (a:=19) (ag (a:=8) (cg c462) (ag (a:=5) (cg c463) (cg c464))) (ag (a:=7) (cg c465) (ag (a:=5) (cg c466) (cg c467))))) (ag (a:=36) (ag (a:=18) (ag (a:=7) (cg c468) (ag (a:=6) (cg c469) (cg c470))) (ag (a:=6) (cg c471) (ag (a:=6) (cg c472) (cg c473)))) (ag (a:=20) (ag (a:=5) (cg c474) (ag (a:=7) (cg c475) (cg c476))) (ag (a:=5) (cg c477) (ag (a:=8) (cg c478) (cg c479))))))
private theorem partOK20 : go 3967 Row314CompFiveGraph.part20.get := (ag (a:=86) (ag (a:=42) (ag (a:=20) (ag (a:=6) (cg c480) (ag (a:=6) (cg c481) (cg c482))) (ag (a:=7) (cg c483) (ag (a:=8) (cg c484) (cg c485)))) (ag (a:=19) (ag (a:=5) (cg c486) (ag (a:=8) (cg c487) (cg c488))) (ag (a:=7) (cg c489) (ag (a:=8) (cg c490) (cg c491))))) (ag (a:=45) (ag (a:=25) (ag (a:=7) (cg c492) (ag (a:=8) (cg c493) (cg c494))) (ag (a:=7) (cg c495) (ag (a:=6) (cg c496) (cg c497)))) (ag (a:=18) (ag (a:=7) (cg c498) (ag (a:=6) (cg c499) (cg c500))) (ag (a:=8) (cg c501) (ag (a:=6) (cg c502) (cg c503))))))
private theorem partOK21 : go 4137 Row314CompFiveGraph.part21.get := (ag (a:=86) (ag (a:=48) (ag (a:=22) (ag (a:=6) (cg c504) (ag (a:=9) (cg c505) (cg c506))) (ag (a:=8) (cg c507) (ag (a:=9) (cg c508) (cg c509)))) (ag (a:=17) (ag (a:=6) (cg c510) (ag (a:=6) (cg c511) (cg c512))) (ag (a:=7) (cg c513) (ag (a:=8) (cg c514) (cg c515))))) (ag (a:=27) (ag (a:=14) (ag (a:=6) (cg c516) (ag (a:=4) (cg c517) (cg c518))) (ag (a:=3) (cg c519) (ag (a:=5) (cg c520) (cg c521)))) (ag (a:=15) (ag (a:=6) (cg c522) (ag (a:=5) (cg c523) (cg c524))) (ag (a:=4) (cg c525) (ag (a:=5) (cg c526) (cg c527))))))
private theorem partOK22 : go 4280 Row314CompFiveGraph.part22.get := (ag (a:=82) (ag (a:=48) (ag (a:=22) (ag (a:=6) (cg c528) (ag (a:=9) (cg c529) (cg c530))) (ag (a:=9) (cg c531) (ag (a:=8) (cg c532) (cg c533)))) (ag (a:=18) (ag (a:=7) (cg c534) (ag (a:=6) (cg c535) (cg c536))) (ag (a:=6) (cg c537) (ag (a:=6) (cg c538) (cg c539))))) (ag (a:=28) (ag (a:=15) (ag (a:=5) (cg c540) (ag (a:=5) (cg c541) (cg c542))) (ag (a:=4) (cg c543) (ag (a:=4) (cg c544) (cg c545)))) (ag (a:=14) (ag (a:=4) (cg c546) (ag (a:=5) (cg c547) (cg c548))) (ag (a:=5) (cg c549) (ag (a:=6) (cg c550) (cg c551))))))
private theorem partOK23 : go 4422 Row314CompFiveGraph.part23.get := (ag (a:=83) (ag (a:=37) (ag (a:=18) (ag (a:=8) (cg c552) (ag (a:=5) (cg c553) (cg c554))) (ag (a:=5) (cg c555) (ag (a:=6) (cg c556) (cg c557)))) (ag (a:=23) (ag (a:=11) (cg c558) (ag (a:=7) (cg c559) (cg c560))) (ag (a:=7) (cg c561) (ag (a:=9) (cg c562) (cg c563))))) (ag (a:=34) (ag (a:=18) (ag (a:=6) (cg c564) (ag (a:=6) (cg c565) (cg c566))) (ag (a:=5) (cg c567) (ag (a:=5) (cg c568) (cg c569)))) (ag (a:=22) (ag (a:=9) (cg c570) (ag (a:=6) (cg c571) (cg c572))) (ag (a:=6) (cg c573) (ag (a:=7) (cg c574) (cg c575))))))
private theorem partOK24 : go 4580 Row314CompFiveGraph.part24.get := (ag (a:=80) (ag (a:=36) (ag (a:=19) (ag (a:=6) (cg c576) (ag (a:=7) (cg c577) (cg c578))) (ag (a:=5) (cg c579) (ag (a:=7) (cg c580) (cg c581)))) (ag (a:=21) (ag (a:=7) (cg c582) (ag (a:=6) (cg c583) (cg c584))) (ag (a:=8) (cg c585) (ag (a:=7) (cg c586) (cg c587))))) (ag (a:=41) (ag (a:=20) (ag (a:=6) (cg c588) (ag (a:=8) (cg c589) (cg c590))) (ag (a:=8) (cg c591) (ag (a:=7) (cg c592) (cg c593)))) (ag (a:=22) (ag (a:=7) (cg c594) (ag (a:=7) (cg c595) (cg c596))) (ag (a:=9) (cg c597) (ag (a:=8) (cg c598) (cg c599))))))
private theorem partOK25 : go 4748 Row314CompFiveGraph.part25.get := (ag (a:=56) (ag (a:=25) (ag (a:=13) (ag (a:=7) (cg c600) (cg c601)) (ag (a:=3) (cg c602) (ag (a:=4) (cg c603) (cg c604)))) (ag (a:=8) (ag (a:=4) (cg c605) (cg c606)) (ag (a:=7) (cg c607) (ag (a:=6) (cg c608) (cg c609))))) (ag (a:=28) (ag (a:=12) (ag (a:=7) (cg c610) (cg c611)) (ag (a:=5) (cg c612) (ag (a:=5) (cg c613) (cg c614)))) (ag (a:=16) (ag (a:=6) (cg c615) (ag (a:=5) (cg c616) (cg c617))) (ag (a:=6) (cg c618) (ag (a:=6) (cg c619) (cg c620))))))
private theorem bookOK : go 0 Row314CompFiveGraph.book.get := (ag (a:=2825) (ag (a:=1479) (ag (a:=674) (ag (a:=189) partOK0 (ag (a:=199) partOK1 partOK2)) (ag (a:=232) partOK3 (ag (a:=263) partOK4 partOK5))) (ag (a:=687) (ag (a:=297) partOK6 (ag (a:=241) partOK7 partOK8)) (ag (a:=332) (ag (a:=141) partOK9 partOK10) (ag (a:=159) partOK11 partOK12)))) (ag (a:=995) (ag (a:=555) (ag (a:=190) partOK13 (ag (a:=203) partOK14 partOK15)) (ag (a:=121) partOK16 (ag (a:=151) partOK17 partOK18))) (ag (a:=460) (ag (a:=147) partOK19 (ag (a:=170) partOK20 partOK21)) (ag (a:=300) (ag (a:=142) partOK22 partOK23) (ag (a:=168) partOK24 partOK25)))))
private theorem used_states_scoped {i u t : ℕ} {target : ThreeHeightSixGateCertificates.Form}
    (known : target ∈ targets)
    (hit : Row314AffineTerminals.Terminal Row314CompFiveGraph.book.get header i u
      (ThreeHeightSixGateCertificates.value target t)) :
    ∃ s ∈ states,i=s.index ∧ u=ThreeHeightSixGateCertificates.value s.parameter t :=
  Core.terminal_states (get_sound modulus_divides bookOK) Data.headers_match hit t target known rfl

end Quick

theorem used_cases {i u t : ℕ} {target : ThreeHeightSixGateCertificates.Form}
    (known : target ∈ [
  ⟨4779864342088762682747181077029242803602,5168038447611752913850001850369979711488⟩,
  ⟨387169011709189777302521667239368667612818,418611114256551986021850149879968356630528⟩,
  ⟨64528168618198300368071096788761317027602,69768519042758664336975024979994726105088⟩,
  ⟨213676587138567700545228510396562,231029321891594808422774159179776⟩,
  ⟨2688673692424929009045289355828949076882,2907021626781611014040626040833113587712⟩,
  ⟨1086815323580768263752160402,1175075896665419557814403072⟩,
  ⟨47261842249656958277394169971729228178,51099989533270506106182879624019574784⟩,
  ⟨53419146784641925136307172183186,57757330472898702105693539794944⟩,
  ⟨2225797782693413404164454470034,2406555436370779254403897491456⟩])
    (hit : Row314CompFiveGraph.Used i u (ThreeHeightSixGateCertificates.value target t)) :
    ∃ (j : ℕ) (claim : Row314EnvelopePaths.Claim)
      (parameter : ThreeHeightSixGateCertificates.Form),
      (j,claim,parameter) ∈ [
      (25,⟨⟨300466,746496⟩,3641⟩,⟨19654501656191556960089,21250649172913403461632⟩),
      (40,⟨⟨1190962,1492992⟩,58255⟩,⟨741932594231137849115376772206,802185145456926418134632497152⟩),
      (49,⟨⟨268210,1119744⟩,100663296⟩,⟨419296035332086548481892,453347182355485940514816⟩),
      (70,⟨⟨388018,746496⟩,11728300729437⟩,⟨7370438121071833860033,7968993439842526298112⟩),
      (79,⟨⟨1161010,1492992⟩,77673⟩,⟨834674168510030080254769677969,902458288639042220401461559296⟩),
      (89,⟨⟨268210,373248⟩,182399631658361502⟩,⟨1257888105996259645445676,1360041547066457821544448⟩),
      (91,⟨⟨295858,373248⟩,134217747⟩,⟨5935460753849102411105211919830,6417481163655411345077059977216⟩),
      (96,⟨⟨470962,497664⟩,77309422272⟩,⟨7728464523241018764459911353,8356095265176316855569088512⟩),
      (126,⟨⟨549298,1119744⟩,147576175988041580544⟩,⟨390499863151541,422212465065984⟩),
      (147,⟨⟨544690,1492992⟩,743620012647989913955347406⟩,⟨145869883486595540855321688141761560,157716017077995389216613826000060416⟩),
      (150,⟨⟨779698,1492992⟩,2594075858162648654⟩,⟨76775397094498264436,83010348331692982272⟩),
      (153,⟨⟨1286578,1492992⟩,127504151657738147677151⟩,⟨1561999452606165,1688849860263936⟩),
      (384,⟨⟨1197874,1492992⟩,102680037370152751596709323114025⟩,⟨1939633,2097152⟩),
      (1453,⟨⟨24855346,26873856⟩,11963091641095531612990885141314414153⟩,⟨0,1⟩),
      (1957,⟨⟨165682,497664⟩,1366⟩,⟨2504022505530090240764309033909,2707374865917126661204384677888⟩),
      (2074,⟨⟨1286578,1492992⟩,44531199705696⟩,⟨1561999452606165,1688849860263936⟩),
      (2124,⟨⟨414514,746496⟩,220503917077181014383351266373643375889567⟩,⟨1669348337020060160509539355939,1804916577278084440802923118592⟩)] ∧
      i=j ∧ Row314CompFiveData.header i=some claim ∧
      u=ThreeHeightSixGateCertificates.value parameter t := by
  obtain ⟨s,member,index,parameter⟩ := Quick.used_states_scoped known hit
  refine ⟨s.index,s.claim,s.parameter,?_,index,?_,parameter⟩
  · change (s.index,s.claim,s.parameter) ∈
      Data.states.map (fun q => (q.index,q.claim,q.parameter))
    exact List.mem_map.mpr ⟨s,member,rfl⟩
  · rw [index]
    exact Data.headers_match s member

#print axioms used_cases
end CollatzConjecture.Row314NineSourceClassifier
