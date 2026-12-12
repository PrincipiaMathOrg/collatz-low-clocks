import Collatz.Ledger.Row314RecursiveTerminalRays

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
