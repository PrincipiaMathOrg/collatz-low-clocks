import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314Exceptional172Trace

open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveData (header)
open Row314CompFiveGraph (book Used)
open Row314AffineTerminals (Terminal)
open ThreeHeightSixGateCertificates (value)
open AffineHelperChain (Hop)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

/-- Zero denotes a primitive affine form. A successor denotes a dependency
index together with the affine change of parameter at that reference. -/
structure Arc where
  target : ℕ
  a : ℕ
  b : ℕ

private def decode (n : Node) (e : Edge) : Option Arc :=
  match e.prior with
  | none => some ⟨0,e.gate.form.constant,e.gate.form.slope⟩
  | some k =>
    match n.deps[k]?, (n.claims header)[k]? with
    | some j, some d =>
      match header j with
      | some q =>
        if q.form=d.form ∧ q.fee=d.fee then
          some ⟨j+1,offset d.form e.gate.form,stride d.form e.gate.form⟩
        else none
      | none => none
    | _, _ => none

private def licensed (i : ℕ) (v : Arc) : Prop :=
  match v.target with
  | 0 => ∀ u, Used i u (v.a+v.b*u)
  | j+1 => ∀ u c, Used j (v.a+v.b*u) c → Used i u c

private theorem edge_sound {i : ℕ} {n : Node} {e : Edge} {v : Arc}
    (hit : book.get i=some n) (mem : e∈n.edges) (hv : decode n e=some v) :
    licensed i v := by
  cases ref : e.prior with
  | none =>
    have id : (⟨0,e.gate.form.constant,e.gate.form.slope⟩ : Arc)=v :=
      Option.some.inj (by simpa only [decode,ref] using hv)
    subst v
    intro u
    exact Terminal.primitive (header:=header) (u:=u) hit mem ref
  | some k =>
    cases depIdx : n.deps[k]? with
    | none => simp [decode,ref,depIdx] at hv
    | some j =>
      cases depClaim : (n.claims header)[k]? with
      | none => simp [decode,ref,depIdx,depClaim] at hv
      | some d =>
        cases hdr : header j with
        | none => simp [decode,ref,depIdx,depClaim,hdr] at hv
        | some q =>
          by_cases same : q.form=d.form ∧ q.fee=d.fee
          · have id : (⟨j+1,offset d.form e.gate.form,stride d.form e.gate.form⟩ : Arc)=v :=
              Option.some.inj (by simpa only [decode,ref,depIdx,depClaim,hdr,if_pos same] using hv)
            subst v
            have claims : q=d := by
              cases q
              cases d
              obtain ⟨rfl,rfl⟩ := same
              rfl
            intro u c child
            exact Terminal.via hit mem ref depClaim (List.mem_of_getElem? depIdx)
              (hdr.trans (congrArg some claims)) child
          · simp [decode,ref,depIdx,depClaim,hdr,same] at hv

abbrev Rows := List (ℕ × List Arc)

/-- A row reproduces the actual ordered edge list of the original graph. -/
def RowValid (p : ℕ × List Arc) : Prop :=
  (book.get p.1).map (fun n => n.edges.map (decode n)) = some (p.2.map some)

def ValidRows : Rows → Prop
  | [] => True
  | p::ps => RowValid p ∧ ValidRows ps

private theorem row_sound {i k : ℕ} {ls : List Arc} {arc : Arc}
    (ok : RowValid (i,ls)) (atSlot : ls[k]?=some arc) : licensed i arc := by
  cases hit : book.get i with
  | none =>
    change (book.get i).map _ = some _ at ok
    simp [hit] at ok
  | some n =>
    have same : n.edges.map (decode n) = ls.map some := Option.some.inj (by
      change (book.get i).map _ = some _ at ok
      simpa only [hit,Option.map_some] using ok)
    have position : some arc ∈ n.edges.map (decode n) := by
      rw [same]
      exact List.mem_map.mpr ⟨arc,List.mem_of_getElem? atSlot,rfl⟩
    obtain ⟨e,mem,eq⟩ := List.mem_map.mp position
    exact edge_sound hit mem eq

private def lookup (i k : ℕ) : Rows → Option Arc
  | [] => none
  | p::ps => if i=p.1 then p.2[k]? else lookup i k ps

private theorem lookup_sound {rs : Rows} (ok : ValidRows rs) {i k : ℕ} {arc : Arc}
    (atSlot : lookup i k rs=some arc) : licensed i arc := by
  induction rs with
  | nil => simp [lookup] at atSlot
  | cons p ps ih =>
    by_cases hi : i=p.1
    · subst i
      have found : p.2[k]?=some arc := by simpa [lookup] using atSlot
      exact row_sound ok.1 found
    · exact ih ok.2 (by simpa [lookup,hi] using atSlot)

private abbrev F := ℕ × ℕ

private def follow (rs : Rows) : List ℕ → ℕ → F → Option F
  | [], _, _ => none
  | k::rest, i, p =>
    match lookup i k rs with
    | none => none
    | some ⟨dest,a,b⟩ =>
      let next : F := (a+b*p.1,b*p.2)
      match dest with
      | 0 => if rest=[] then some next else none
      | j+1 => follow rs rest j next

private theorem follow_sound {rs : Rows} (ok : ValidRows rs) (trail : List ℕ)
    {i : ℕ} {p f : F} (passed : follow rs trail i p=some f) (u : ℕ) :
    Used i (p.1+p.2*u) (f.1+f.2*u) := by
  induction trail generalizing i p f with
  | nil => simp [follow] at passed
  | cons k rest ih =>
    cases pick : lookup i k rs with
    | none => simp [follow,pick] at passed
    | some arc =>
      obtain ⟨dest,a,b⟩ := arc
      have good := lookup_sound ok pick
      have rebase : a+b*p.1+(b*p.2)*u=a+b*(p.1+p.2*u) := by ring
      cases dest with
      | zero =>
        cases rest with
        | nil =>
          have id : (a+b*p.1,b*p.2)=f :=
            Option.some.inj (by simpa [follow,pick] using passed)
          subst f
          change Used i (p.1+p.2*u) (a+b*p.1+(b*p.2)*u)
          rw [rebase]
          exact good _
        | cons _ _ => simp [follow,pick] at passed
      | succ j =>
        have tail : follow rs rest j (a+b*p.1,b*p.2)=some f := by
          simpa only [follow,pick] using passed
        have next := ih tail
        change Used j (a+b*p.1+(b*p.2)*u) (f.1+f.2*u) at next
        rw [rebase] at next
        exact good _ _ next

/-- Check every hop against the primitive reached by its ordered edge slots,
requiring one trail per hop and using the identity original-root parameter. -/
def checks (rs : Rows) (root : ℕ) : List Hop → List (List ℕ) → Bool
  | [], [] => true
  | g::gs, t::ts =>
    decide (follow rs t root (0,1)=some (g.form.constant,g.form.slope)) && checks rs root gs ts
  | _, _ => false

theorem certified {rs : Rows} (ok : ValidRows rs) {root : ℕ} {hops : List Hop}
    {trails : List (List ℕ)} (pass : checks rs root hops trails=true)
    {g : Hop} (mem : g∈hops) (u : ℕ) : Used root u (value g.form u) := by
  induction hops generalizing trails with
  | nil => cases mem
  | cons head tail ih =>
    cases trails with
    | nil => simp [checks] at pass
    | cons t ts =>
      obtain ⟨here,later⟩ := Bool.and_eq_true_iff.mp pass
      rcases List.mem_cons.mp mem with eq | other
      · subst head
        have step := follow_sound ok t (of_decide_eq_true here) u
        simpa [value] using step
      · exact ih later other

end CollatzConjecture.Row314Exceptional172Trace
