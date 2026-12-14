import Collatz.Community.Ledger.OriginalNativeOwnerTable
import Collatz.Community.Ledger.Row314CheckedSegments
namespace CollatzConjecture.OriginalNativeOwnerGraph
open Row314CheckedSegments (Segment)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Edge Claim)
open ThreeHeightSixGateCertificates (value)
open OriginalNativeOwnerTable (level)
open OriginalOwnerGateFloor (Dips primitive slope)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private offset stride rebase_at from Collatz.Community.Ledger.Row224HeightThreeDAG

def test (i : ℕ) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => primitive (level i) n.claim.form e.gate.form
  | some _ => n.deps.all (fun j=>slope (level i) n.claim.form (level j) e.gate.form)

def node (i : ℕ) (n : Node) : Bool := n.edges.all (test i n)
def batch : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => node i n && batch (i+1) ns

def Checks {header : Header} {start count : ℕ} (book : Segment header start count) :=
  ∀ i n,book.get i=some n → node (start+i) n=true

private theorem scan {i k : ℕ} {ns : List Node} {n : Node} (ok : batch i ns=true) (at' : ns[k]?=some n) :
    node (i+k) n=true := by
  induction ns generalizing i k with
  | nil => simp at at'
  | cons a ns ih =>
    obtain ⟨first,tail⟩:=Bool.and_eq_true_iff.mp ok
    cases k with
    | zero => simp at at';subst n;simpa using first
    | succ k => exact (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih tail at')

theorem leaf {header : Header} {start : ℕ} {nodes : List Node}
    (checked : Row314EnvelopeFootprintBatch.check header start nodes=true)
    (ok : batch start nodes=true) : Checks (Row314CheckedSegments.ofList checked) := by
  intro i n found
  exact scan ok found

theorem join {header : Header} {start a b : ℕ} {l : Segment header start a}
    {r : Segment header (start+a) b} (left : Checks l) (right : Checks r) : Checks (Row314CheckedSegments.append l r) := by
  intro i n at'
  change (if i<a then l.get i else r.get (i-a))=some n at at'
  split at at'
  · exact left _ _ at'
  · have z:=right _ _ at'
    convert z using 2 <;> omega

theorem terminal {header : Header} {length : ℕ} {book : Segment header 0 length} (checks : Checks book)
    {i u c : ℕ} (used : Row314AffineTerminals.Terminal book.get header i u c)
    (row : c%576=82) (non : ¬Dips c) :
    ∀ r, header i=some r → level i*value r.form u≤64*c := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro r has
    have sound:=book.valid i n found
    simp only [Nat.zero_add] at sound
    have eq:=matches_eq sound.1 has
    subst r
    have test':=List.all_eq_true.mp (checks i n found) e mem
    simp only [Nat.zero_add,test,bare] at test'
    exact OriginalOwnerGateFloor.primitive_sound test' u row non
  | @via i u n e k d j c found mem ref dep member index used ih =>
    intro r has
    have sound:=book.valid i n found
    simp only [Nat.zero_add] at sound
    have eq:=matches_eq sound.1 has
    subst r
    have tested:=List.all_eq_true.mp (checks i n found) e mem
    simp only [Nat.zero_add,test,ref] at tested
    have small:=OriginalOwnerGateFloor.slope_sound (List.all_eq_true.mp tested j member) u
    obtain ⟨_,_,_,_,verified,_⟩:=sound
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=of_decide_eq_true (List.all_eq_true.mp verified e mem)
    simp only [Cost,ref,dep] at cost
    obtain ⟨reb,_,_⟩:=cost
    have previous:=ih row non d index
    rw [rebase_at reb u] at previous
    exact small.trans previous
#print axioms terminal
end CollatzConjecture.OriginalNativeOwnerGraph
