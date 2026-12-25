import Collatz.Community.Ledger.Row314CompFiveGraph

namespace CollatzConjecture.Row314TerminalAffineTable
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Header Node)
open Row314AffineTerminals (Terminal)
open ThreeHeightSixGateCertificates (Form value)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

/-- Equality of the whole prior claim, including its tariff. -/
private def agrees (header : Header) (j : ℕ) (d : Claim) : Bool :=
  match header j with
  | none => false
  | some a => decide (a.form=d.form ∧ a.fee=d.fee)

private theorem agrees_iff (header : Header) (j : ℕ) (d : Claim) :
    agrees header j d=true ↔ header j=some d := by
  cases h : header j with
  | none => simp [agrees,h]
  | some a => cases a;cases d;simp [agrees,h]

def composed (f src gate : Form) : Form :=
  ⟨f.constant+f.slope*offset src gate,f.slope*stride src gate⟩

theorem at_parameter (f src gate : Form) (u : ℕ) :
    value (composed f src gate) u = value f (offset src gate + stride src gate*u) := by
  unfold value composed;ring

private def edgeForms (header : Header) (children : ℕ → List Form) (n : Node) (e : Edge) : List Form :=
  match e.prior with
  | none => [e.gate.form]
  | some k => match (n.claims header)[k]? with
    | none => []
    | some d => n.deps.flatMap (fun j => if agrees header j d then
        (children j).map (fun f => composed f d.form e.gate.form) else [])

def forms (graph : ℕ → Option Node) (header : Header) : ℕ → ℕ → List Form
  | 0, _ => []
  | fuel+1, i => match graph i with
    | none => []
    | some n => n.edges.flatMap (edgeForms header (forms graph header fuel) n)

private theorem sound {g : ℕ → Option Node} {hd : Header} (fuel : ℕ) {i : ℕ} {f : Form}
    (mem : f ∈ forms g hd fuel i) (u : ℕ) : Terminal g hd i u (value f u) := by
  induction fuel generalizing i f u with
  | zero => simp [forms] at mem
  | succ fuel ih =>
    cases lookup : g i with
    | none => simp [forms,lookup] at mem
    | some n =>
      rw [forms,lookup] at mem
      obtain ⟨e,me,edge⟩ := List.mem_flatMap.mp mem
      cases prior : e.prior with
      | none =>
        have eq : f=e.gate.form := by simpa [edgeForms,prior] using edge
        rw [eq];exact .primitive lookup me prior
      | some k =>
        cases target : (n.claims hd)[k]? with
        | none => simp [edgeForms,prior,target] at edge
        | some d =>
          simp only [edgeForms,prior,target] at edge
          obtain ⟨j,mj,path⟩ := List.mem_flatMap.mp edge
          by_cases match' : agrees hd j d=true
          · simp only [match',if_true] at path
            obtain ⟨p,mp,rfl⟩ := List.mem_map.mp path
            rw [at_parameter]
            exact .via lookup me prior target mj ((agrees_iff ..).mp match') (ih mp _)
          · simp [match'] at path

private theorem complete {g : ℕ → Option Node} {hd : Header}
    (valid : ∀ i n,g i=some n → n.Valid hd i) {i u c : ℕ} (use : Terminal g hd i u c) :
    ∀ fuel, i<fuel → ∃ f ∈ forms g hd fuel i, c=value f u := by
  induction use with
  | @primitive i u n e lookup me bare =>
    intro fuel bound
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨e.gate.form,?_,rfl⟩
      rw [forms,lookup]
      exact List.mem_flatMap.mpr ⟨e,me,by simp [edgeForms,bare]⟩
  | @via i u n e k d j c lookup me prior target mj hit child ih =>
    intro fuel bound
    cases fuel with
    | zero => omega
    | succ fuel =>
      have lower : j < i := of_decide_eq_true (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp (valid i n lookup).2.1 j mj)).1
      obtain ⟨f,mf,atChild⟩ := ih fuel (by omega)
      refine ⟨composed f d.form e.gate.form,?_,atChild.trans (at_parameter ..).symm⟩
      rw [forms,lookup]
      refine List.mem_flatMap.mpr ⟨e,me,?_⟩
      simp only [edgeForms,prior,target]
      refine List.mem_flatMap.mpr ⟨j,mj,?_⟩
      have equal := (agrees_iff hd j d).mpr hit
      simp only [equal,if_true]
      exact List.mem_map.mpr ⟨f,mf,rfl⟩

/-- Every entry denotes an actual natural-parameter progression in the original
DAG. Every actual terminal occurs with exactly the selected source parameter. -/
def book (i : ℕ) : List Form := forms Row314CompFiveGraph.book.get Row314CompFiveData.header (i+1) i

theorem used_iff (i u c : ℕ) : Row314CompFiveGraph.Used i u c ↔ ∃ f ∈ book i,c=value f u := by
  constructor
  · intro use
    exact complete (g:=Row314CompFiveGraph.book.get) (hd:=Row314CompFiveData.header) (fun j n h => by simpa only [Nat.zero_add] using Row314CompFiveGraph.book.valid j n h)
      use (i+1) (Nat.lt_succ_self i)
  · rintro ⟨f,mf,rfl⟩;exact sound (i+1) mf u

#print axioms used_iff
end CollatzConjecture.Row314TerminalAffineTable
