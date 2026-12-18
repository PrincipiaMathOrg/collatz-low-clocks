import Collatz.Community.Ledger.Row314Exact64IssuerBlock0
import Collatz.Community.Ledger.Row314Exact64IssuerBlock1
import Collatz.Community.Ledger.Row314Exact64IssuerBlock2

namespace CollatzConjecture.Row314Exact64IssuerClosed
open Row314Exact64IssuerTest (Good join)

theorem complete : Good 0 4865 :=
  (join Row314Exact64IssuerBlock0.complete (join Row314Exact64IssuerBlock1.complete Row314Exact64IssuerBlock2.complete))

open ThreeHeightSixGateCertificates (value)
open Row314Exact64IssuerTest (ports buyers)

/-- Every original used path on the exact (1,64) buyer comes from one of the four primitive ports. -/
theorem classify {i v c j : ℕ} (path : Row314CompFiveGraph.Used i v c)
    (eqn : c=15537168736848894437650+42501298345826806923264*j) :
    ∃ p∈ports, i=p.index ∧ c=value p.gate v ∧ ∃ w, v=value p.phase w :=
  Row314Exact64IssuerTest.classify complete path (f := ⟨15537168736848894437650,42501298345826806923264⟩) (by simp [buyers]) eqn

open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open private within safeRef from Collatz.Community.Ledger.Row314Exact64IssuerTest

/-- No prior edge in the original inventory can carry an exact (1,64) endpoint under its actual rebasing. -/
theorem no_reference {i v k h j : ℕ} {n : Node} {e : Edge} {d : Claim}
    (found : book.get i=some n) (member : e∈n.edges) (ref : e.prior=some k)
    (dep : (n.claims header)[k]?=some d) (indexIn : h∈n.deps) (lookup : header h=some d)
    (prev : Used h (offset d.form e.gate.form + stride d.form e.gate.form*v)
      (15537168736848894437650+42501298345826806923264*j)) : False := by
  obtain ⟨p,mp,rfl,_,w,phaseHit⟩ := classify prev rfl
  have bits := complete _ (Nat.zero_le _) (within found)
  rw [Row314Exact64IssuerTest.sample,found] at bits
  have safe := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bits).2 p mp
  unfold safeRef at safe
  rw [if_pos indexIn] at safe
  have edge := List.all_eq_true.mp safe e member
  have same : d.form=p.source := Row314Exact64IssuerTest.source mp lookup
  simp only [ref,dep,if_pos same] at edge
  exact Row314BoardB16IssuerTest.miss edge v w phaseHit

#print axioms complete
#print axioms classify
#print axioms no_reference
end CollatzConjecture.Row314Exact64IssuerClosed
