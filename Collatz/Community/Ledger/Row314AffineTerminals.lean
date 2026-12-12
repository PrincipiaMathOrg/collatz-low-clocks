import Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

namespace CollatzConjecture.Row314AffineTerminals

open ThreeHeightSixGateCertificates (Form Gate value endpoint upper connects)
open Row314EnvelopePaths (Claim Edge Valid)
open Row314EnvelopeFootprint (Buyer)
open Row314EnvelopeFootprintBatch (Node Header)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private offset stride rebase_at cost_at from Collatz.Community.Ledger.Row224HeightThreeDAG
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

/-- Primitive physical donors reached from a particular certified node and
parameter. A dependency is followed at its actual rebased parameter. -/
inductive Terminal (graph : ℕ → Option Node) (header : Header) : ℕ → ℕ → ℕ → Prop where
  | primitive {i u n e} (hit : graph i = some n) (mem : e ∈ n.edges)
      (bare : e.prior = none) : Terminal graph header i u (value e.gate.form u)
  | via {i u n e k d j c} (hit : graph i = some n) (mem : e ∈ n.edges)
      (ref : e.prior = some k) (dep : (n.claims header)[k]? = some d)
      (member : j ∈ n.deps) (index : header j = some d)
      (below : Terminal graph header j
        (offset d.form e.gate.form + stride d.form e.gate.form*u) c) :
      Terminal graph header i u c

private theorem walkAt {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {n : Claim} {deps : List Claim} {es : List Edge} {a b : Form} {u : ℕ}
    (ok : es.all (fun e => decide (ValidEdge n deps e)) = true)
    (walk : connects a (es.map Edge.gate) b = true)
    (gates : ∀ e ∈ es, P (value e.gate.form u) ↔ P (9*value e.gate.form u-1)) :
    P (value a u) ↔ P (value b u) := by
  induction es generalizing a with
  | nil => rw [show a = b from of_decide_eq_true walk]
  | cons e es ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨atHead,next⟩ := Bool.and_eq_true_iff.mp walk
    obtain ⟨pos,precise,_⟩ : ValidEdge n deps e := of_decide_eq_true first
    obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=u) pos precise
    have eq := lo.symm.trans ((gates e List.mem_cons_self).trans hi)
    have head : P (value e.gate.entry u) ↔ P (value e.gate.exit u) := by
      cases rev : e.gate.backwards
      · simpa [Gate.entry,Gate.exit,rev] using eq
      · simpa [Gate.entry,Gate.exit,rev] using eq.symm
    rw [show a = e.gate.entry from of_decide_eq_true atHead]
    exact head.trans (ih rest next (fun g mem => gates g (List.mem_cons_of_mem e mem)))

/-- Only the actual terminal values of the certified walk must be purchased.
Every budget is compared with that of the original node at the same input. -/
theorem pay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {graph : ℕ → Option Node} {header : Header}
    (valid : ∀ i n, graph i = some n → n.Valid header i)
    (present : ∀ i d, header i = some d → ∃ n, graph i = some n)
    (i : ℕ) : ∀ n, graph i = some n → ∀ u,
    Buyer (Terminal graph header i u) P (n.claim.fee*value n.claim.form u) →
    (P (value n.claim.form u) ↔ P (9*value n.claim.form u-1)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro n hit u buy
    obtain ⟨_,indices,pos,precise,checked,links⟩ := valid i n hit
    obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=u) pos precise
    apply lo.trans
    apply Iff.trans _ hi.symm
    apply walkAt inv checked links
    intro e mem
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=
      of_decide_eq_true (List.all_eq_true.mp checked e mem)
    cases tag : e.prior with
    | none =>
      simp only [Cost,tag] at cost
      obtain ⟨row,fixed,protect,base,step⟩ := cost
      apply buy _ (.primitive hit mem tag) (mod_val _ u _ _ row fixed) (avoids_at protect u)
      simpa using cost_at (f:=n.claim.form) (g:=e.gate.form) (fee:=n.claim.fee) (cost:=1) u
        (by simpa using base) (by simpa using step)
    | some k =>
      cases dep : (n.claims header)[k]? with
      | none => simp [Cost,tag,dep] at cost
      | some d =>
        simp only [Cost,tag,dep] at cost
        obtain ⟨reb,base,step⟩ := cost
        have member : d ∈ n.deps.filterMap header := List.mem_of_getElem? dep
        obtain ⟨j,jmem,atJ⟩ := List.mem_filterMap.mp member
        have small := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp indices j jmem)).1
        obtain ⟨child,childHit⟩ := present j d atJ
        have same := matches_eq (valid j child childHit).1 atJ
        have earlier := ih j small child childHit (offset d.form e.gate.form + stride d.form e.gate.form*u)
        rw [←same,rebase_at reb u] at earlier
        apply earlier
        intro c donor row protect size
        exact buy c (.via hit mem tag dep jmem atJ donor) row protect
          (Nat.le_trans size (cost_at u base step))

#print axioms pay
end CollatzConjecture.Row314AffineTerminals
