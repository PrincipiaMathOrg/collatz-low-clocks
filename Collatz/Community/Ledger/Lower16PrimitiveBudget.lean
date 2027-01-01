import Collatz.Community.Ledger.Row314AffineTerminals
namespace CollatzConjecture.Lower16PrimitiveBudget
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Edge)
open Row314AffineTerminals (Terminal)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 35000
set_option maxHeartbeats 8000000
abbrev Shape := ℕ×ℕ
def bind (x : Shape) (z : ℕ) := x.1+x.2*z
def buyer : Shape := (2223208050643090,5135673858195456)
def siblings : List Shape := [(2193284489633938,5066549580791808),(274160561204242,633318697598976),(2193284489633362,5066549580791808)]
def slice (f : Form) (x : Shape) : Shape := (f.constant+f.slope*x.1,f.slope*x.2)
def compose (a s : ℕ) (x : Shape) : Shape := (a+s*x.1,s*x.2)
def allowed (x : Shape) : Bool := decide (buyer.1≤x.1 ∧ buyer.2≤x.2) || siblings.contains x
def Result (z c : ℕ) := bind buyer z≤c ∨ ∃ f∈siblings,c=bind f z

theorem allowed_at {x : Shape} (ok : allowed x=true) (z : ℕ) : Result z (bind x z) :=by
  rcases Bool.or_eq_true_iff.mp ok with big|yes
  · obtain ⟨a,s⟩:=of_decide_eq_true big
    exact .inl (Nat.add_le_add a (Nat.mul_le_mul_right z s))
  · exact .inr ⟨x,by simpa using yes,rfl⟩

def branch (head : Header) (rec : ℕ→Shape→Bool) (n : Node) (x : Shape) (e : Edge) : Bool :=
  match e.prior with
  | none => allowed (slice e.gate.form x)
  | some k => match (n.claims head)[k]? with
    | none => false
    | some d => n.deps.all fun j=>match head j with
      | none=>true
      | some q=>if q.form=d.form ∧ q.fee=d.fee then rec j
          (compose (offset d.form e.gate.form) (stride d.form e.gate.form) x) else true

def inspect (graph : ℕ→Option Node) (head : Header) : ℕ→ℕ→Shape→Bool
  | 0,_,_=>false
  | depth+1,i,x=>(graph i).any (fun n=>n.edges.all (branch head (inspect graph head depth) n x))

theorem sound {graph : ℕ→Option Node} {head : Header} {depth i u c : ℕ} {x : Shape} (z : ℕ)
    (ok : inspect graph head depth i x=true) (used : Terminal graph head i u c) (atParam : u=bind x z) :
    Result z c :=by
  induction depth generalizing x i u c with
  | zero=>simp [inspect] at ok
  | succ depth ih=>
    cases used with
    | primitive found mem bare=>
      simp only [inspect,found,Option.any_some] at ok
      have eok:=List.all_eq_true.mp ok _ mem
      simp only [branch,bare] at eok
      have bound:=allowed_at eok z
      apply (show value _ u=bind (slice _ x) z from by rw [atParam];unfold value slice bind;ring).symm ▸ bound
    | via found mem ref dep member index below=>
      simp only [inspect,found,Option.any_some] at ok
      have eok:=List.all_eq_true.mp ok _ mem
      simp only [branch,ref,dep] at eok
      have sub:=List.all_eq_true.mp eok _ member
      simp only [index,and_self,if_true] at sub
      apply ih sub below
      rw [atParam];unfold compose bind;ring
#print axioms sound
end CollatzConjecture.Lower16PrimitiveBudget
