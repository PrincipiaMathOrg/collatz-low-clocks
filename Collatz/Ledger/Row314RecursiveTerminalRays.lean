import Collatz.Ledger.Row314BatchSiblingCircuits

namespace CollatzConjecture.Row314RecursiveTerminalRays
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314BatchSiblingCircuits (Listed)
open private listed_used from Collatz.Ledger.Row314BatchSiblingCircuits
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
