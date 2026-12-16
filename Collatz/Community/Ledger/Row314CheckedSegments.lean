import Collatz.Community.Ledger.Row314AffineTerminals

namespace CollatzConjecture.Row314CheckedSegments

open Row314EnvelopePaths (Claim)
open Row314EnvelopeFootprint (Buyer)
open Row314EnvelopeFootprintBatch (Header Node check)
open Row314AffineTerminals (Terminal)
open ThreeHeightSixGateCertificates (value)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

/-- A random-access interval of checked nodes. The interval starts at the
specified global header index and has no gaps below its count. -/
structure Segment (header : Header) (start count : ℕ) where
  get : ℕ → Option Node
  valid : ∀ k n, get k = some n → n.Valid header (start+k)
  present : ∀ k, k < count → ∃ n, get k = some n

private theorem checkedGet {header : Header} {start : ℕ} {nodes : List Node}
    (ok : check header start nodes = true) {k : ℕ} {n : Node} (hit : nodes[k]? = some n) :
    n.Valid header (start+k) := by
  induction nodes generalizing start k with
  | nil => simp at hit
  | cons a rest ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have eq : a = n := Option.some.inj hit
      exact eq ▸ (of_decide_eq_true first)
    | succ k =>
      have later := ih tail (show rest[k]? = some n from hit)
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using later

def ofList {header : Header} {start : ℕ} {nodes : List Node}
    (ok : check header start nodes = true) : Segment header start nodes.length where
  get k := nodes[k]?
  valid _ _ := checkedGet ok
  present k lt := ⟨nodes[k], List.getElem?_eq_getElem lt⟩

def append {header : Header} {start a b : ℕ} (left : Segment header start a)
    (right : Segment header (start+a) b) : Segment header start (a+b) where
  get k := if k < a then left.get k else right.get (k-a)
  valid k n hit := by
    split at hit
    · exact left.valid k n hit
    · have eq : start+a+(k-a) = start+k := by omega
      exact eq ▸ right.valid (k-a) n hit
  present k lt := by
    split
    · rename_i hk
      exact left.present k hk
    · exact right.present (k-a) (by omega)

/-- An actual header lookup identifies the node used by the pointed payment. -/
theorem headerPay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {header : Header} {count : ℕ} (book : Segment header 0 count)
    (bounded : ∀ i d, header i = some d → i < count) {i d}
    (hit : header i = some d) (u : ℕ)
    (buy : Buyer (Terminal book.get header i u) P (d.fee*value d.form u)) :
    (P (value d.form u) ↔ P (9*value d.form u-1)) := by
  have valid (j n) (found : book.get j = some n) : n.Valid header j := by
    simpa only [Nat.zero_add] using book.valid j n found
  have present (j d') (found : header j = some d') := book.present j (bounded j d' found)
  obtain ⟨n,found⟩ := present i d hit
  have agree := matches_eq (valid i n found).1 hit
  have pay := Row314AffineTerminals.pay inv valid present i n found u
  rw [←agree] at pay
  exact pay buy

#print axioms headerPay
end CollatzConjecture.Row314CheckedSegments
