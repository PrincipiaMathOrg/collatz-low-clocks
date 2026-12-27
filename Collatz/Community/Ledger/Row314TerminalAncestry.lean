import Collatz.Community.Ledger.Row314CompFiveGraph

namespace CollatzConjecture.Row314TerminalAncestry

open ThreeHeightSixGateCertificates (value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

/-- A primitive occurrence contributes the value of its actual unreferenced gate. -/
def Primitive (graph : ℕ → Option Node) (i u c : ℕ) : Prop :=
  ∃ n e, graph i = some n ∧ e ∈ n.edges ∧ e.prior = none ∧ c = value e.gate.form u

theorem primitive_terminal {graph : ℕ → Option Node} {header : Header} {i u c : ℕ}
    (h : Primitive graph i u c) : Terminal graph header i u c := by
  obtain ⟨n,e,hit,mem,bare,rfl⟩ := h
  exact .primitive hit mem bare

/-- The reference data consumed by the canonical terminal constructor. -/
structure Reference (graph : ℕ → Option Node) (header : Header) (parent child : ℕ) where
  node : Node
  edge : Edge
  slot : ℕ
  claim : Claim
  parentHit : graph parent = some node
  edgeMem : edge ∈ node.edges
  prior : edge.prior = some slot
  slotHit : (node.claims header)[slot]? = some claim
  childMem : child ∈ node.deps
  childHit : header child = some claim

def Reference.childParameter {graph header parent child}
    (r : Reference graph header parent child) (u : ℕ) : ℕ :=
  offset r.claim.form r.edge.gate.form + stride r.claim.form r.edge.gate.form * u

theorem Reference.childParameter_eq {graph header parent child}
    (r : Reference graph header parent child) (u : ℕ) :
    r.childParameter u = (r.edge.gate.form.constant - r.claim.form.constant) / r.claim.form.slope +
      r.edge.gate.form.slope / r.claim.form.slope * u := rfl

theorem Reference.terminal_subset {graph header parent child}
    (r : Reference graph header parent child) {u c : ℕ}
    (h : Terminal graph header child (r.childParameter u) c) : Terminal graph header parent u c :=
  .via r.parentHit r.edgeMem r.prior r.slotHit r.childMem r.childHit h

/-- Occurrences pair a node index with its current affine parameter. -/
def Child (graph : ℕ → Option Node) (header : Header) (child parent : ℕ × ℕ) : Prop :=
  ∃ r : Reference graph header parent.1 child.1, child.2 = r.childParameter parent.2

theorem child_terminal_subset {graph header} {child parent : ℕ × ℕ} {c : ℕ}
    (r : Child graph header child parent) (h : Terminal graph header child.1 child.2 c) :
    Terminal graph header parent.1 parent.2 c := by
  obtain ⟨r,eq⟩ := r
  rw [eq] at h
  exact r.terminal_subset h

theorem ancestor_terminal_subset {graph header} {child parent : ℕ × ℕ} {c : ℕ}
    (path : Relation.ReflTransGen (Child graph header) child parent)
    (h : Terminal graph header child.1 child.2 c) : Terminal graph header parent.1 parent.2 c := by
  induction path with
  | refl => exact h
  | tail _ step ih => exact child_terminal_subset step ih

theorem compFive_primitive_used {i u c : ℕ} (h : Primitive Row314CompFiveGraph.book.get i u c) :
    Row314CompFiveGraph.Used i u c :=
  primitive_terminal h

theorem compFive_reference_used {i j u c : ℕ}
    (r : Reference Row314CompFiveGraph.book.get Row314CompFiveData.header i j)
    (h : Row314CompFiveGraph.Used j (r.childParameter u) c) : Row314CompFiveGraph.Used i u c :=
  r.terminal_subset h

theorem compFive_ancestor_used {child parent : ℕ × ℕ} {c : ℕ}
    (path : Relation.ReflTransGen (Child Row314CompFiveGraph.book.get Row314CompFiveData.header) child parent)
    (h : Row314CompFiveGraph.Used child.1 child.2 c) : Row314CompFiveGraph.Used parent.1 parent.2 c :=
  ancestor_terminal_subset path h

#print axioms primitive_terminal
#print axioms Reference.childParameter_eq
#print axioms Reference.terminal_subset
#print axioms child_terminal_subset
#print axioms ancestor_terminal_subset
#print axioms compFive_primitive_used
#print axioms compFive_reference_used
#print axioms compFive_ancestor_used

end CollatzConjecture.Row314TerminalAncestry
