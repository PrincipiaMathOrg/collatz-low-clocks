import Collatz.Community.Ledger.Row314RunOneSourceIssuerBlock0
import Collatz.Community.Ledger.Row314RunOneSourceIssuerBlock1
import Collatz.Community.Ledger.Row314RunOneSourceIssuerBlock2

namespace CollatzConjecture.Row314RunOneSourceIssuerClosed
open Row314RunOneSourceIssuerTest (Good join)

theorem complete : Good 0 4865 :=
  (join Row314RunOneSourceIssuerBlock0.complete (join Row314RunOneSourceIssuerBlock1.complete Row314RunOneSourceIssuerBlock2.complete))

open ThreeHeightSixGateCertificates (value)
open Row314RunOneSourceIssuerTest (ports buyers)

/-- Every original used path on the exact full signed tube buyer comes from one of the four primitive ports. -/
theorem classify {i v c j : ℕ} (path : Row314CompFiveGraph.Used i v c)
    (eqn : c=8595730+9437184*j) :
    ∃ p∈ports, i=p.index ∧ c=value p.gate v ∧ ∃ w, v=value p.phase w :=
  Row314RunOneSourceIssuerTest.classify complete path (f := ⟨8595730,9437184⟩) (by simp [buyers]) eqn

open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open private within safeRef from Collatz.Community.Ledger.Row314RunOneSourceIssuerTest

/-- No prior edge in the original inventory can carry an exact full signed tube endpoint under its actual rebasing. -/
theorem no_reference {i v k h j : ℕ} {n : Node} {e : Edge} {d : Claim}
    (found : book.get i=some n) (member : e∈n.edges) (ref : e.prior=some k)
    (dep : (n.claims header)[k]?=some d) (indexIn : h∈n.deps) (lookup : header h=some d)
    (prev : Used h (offset d.form e.gate.form + stride d.form e.gate.form*v)
      (8595730+9437184*j)) : False := by
  obtain ⟨p,mp,rfl,_,w,phaseHit⟩ := classify prev rfl
  have bits := complete _ (Nat.zero_le _) (within found)
  rw [Row314RunOneSourceIssuerTest.sample,found] at bits
  have safe := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bits).2 p mp
  unfold safeRef at safe
  rw [if_pos indexIn] at safe
  have edge := List.all_eq_true.mp safe e member
  have same : d.form=p.source := Row314RunOneSourceIssuerTest.source mp lookup
  simp only [ref,dep,if_pos same] at edge
  exact Row314BoardB16IssuerTest.miss edge v w phaseHit

#print axioms complete
#print axioms classify
#print axioms no_reference
end CollatzConjecture.Row314RunOneSourceIssuerClosed
