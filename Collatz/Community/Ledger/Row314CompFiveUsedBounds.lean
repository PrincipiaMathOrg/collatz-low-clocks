import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314OwnTwoLift

namespace CollatzConjecture.Row314CompFiveUsedBounds

open ThreeHeightSixGateCertificates (value)
open Row314EnvelopePaths (Claim)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)
open Row314OwnTwoLift (OwnOne)
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private rebase_at cost_at from Collatz.Community.Ledger.Row224HeightThreeDAG
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- This extracts the phase and budget part of the existing terminal-payment
induction. It reuses Node.Valid and performs no new closed data checks. -/
private theorem terminal_spec {graph : ℕ → Option Node} {header : Header}
    (valid : ∀ i n,graph i = some n → n.Valid header i)
    {i u c : ℕ} (used : Terminal graph header i u c) :
    ∀ d : Claim,header i = some d → OwnOne c ∧ c ≤ d.fee*value d.form u := by
  induction used with
  | @primitive i u n e node member bare =>
    intro d head
    obtain ⟨matchHeader,_,_,_,checked,_⟩ := valid i n node
    have same : d=n.claim := matches_eq matchHeader head
    subst d
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp checked e member)
    simp only [Cost,bare] at cost
    obtain ⟨row,flat,safe,base,slope⟩ := cost
    refine ⟨⟨mod_val _ u _ _ row flat,avoids_at safe u⟩,?_⟩
    simpa using cost_at (f := n.claim.form) (g := e.gate.form)
      (fee := n.claim.fee) (cost := 1) u (by simpa using base) (by simpa using slope)
  | @via i u n e k dst j c node member prior dep childMember childHeader child ih =>
    intro d head
    obtain ⟨matchHeader,_,_,_,checked,_⟩ := valid i n node
    have same : d=n.claim := matches_eq matchHeader head
    subst d
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp checked e member)
    simp only [Cost,prior,dep] at cost
    obtain ⟨rebase,base,slope⟩ := cost
    obtain ⟨one,bound⟩ := ih dst childHeader
    refine ⟨one,?_⟩
    rw [rebase_at rebase u] at bound
    exact bound.trans (cost_at u base slope)

/-- Every actual Used witness already carries the original full-Claim fee
bound and the exact OwnOne phase, at its unchanged owner parameter. -/
theorem used_spec {i u c : ℕ} {d : Row314EnvelopePaths.Claim}
    (head : Row314CompFiveData.header i = some d)
    (used : Row314CompFiveGraph.Used i u c) :
    Row314OwnTwoLift.OwnOne c ∧ c ≤ d.fee*ThreeHeightSixGateCertificates.value d.form u := by
  apply terminal_spec (graph := Row314CompFiveGraph.book.get)
    (header := Row314CompFiveData.header) ?_ used d head
  intro j n node
  simpa only [Nat.zero_add] using Row314CompFiveGraph.book.valid j n node

#print axioms used_spec
end CollatzConjecture.Row314CompFiveUsedBounds
