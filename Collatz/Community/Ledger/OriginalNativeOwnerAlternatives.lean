import Collatz.Community.Ledger.OriginalNativeOwnerGraph
import Collatz.Community.Ledger.OriginalInverseOwnerClock
namespace CollatzConjecture.OriginalNativeOwnerAlternatives
open Row314CheckedSegments (Segment)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Edge Claim)
open ThreeHeightSixGateCertificates (Form value)
open OriginalNativeOwnerTable (level)
open OriginalNativeOwnerGraph (Checks test node)
open OriginalOwnerGateFloor (primitive slope)
open OriginalInverseOwnerClock (Short verified_desk)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private offset stride rebase_at from Collatz.Community.Ledger.Row224HeightThreeDAG
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

private theorem priced {n : ℕ} {owner f : Form} (ok : primitive n owner f=true) (u : ℕ)
    (row : value f u%576=82) (non : ¬Short (value f u)) : n*value owner u≤64*value f u := by
  unfold primitive at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with (((fit|apart)|a)|b)
  · exact OriginalOwnerGateFloor.slope_sound fit u
  · exact ((avoids_at (of_decide_eq_true apart) u) row).elim
  · exact (non (verified_desk a u (Or.inl rfl))).elim
  · exact (non (verified_desk b u (Or.inr rfl))).elim

theorem terminal {header : Header} {length : ℕ} {book : Segment header 0 length} (checks : Checks book)
    {i u c : ℕ} (used : Row314AffineTerminals.Terminal book.get header i u c)
    (row : c%576=82) (non : ¬Short c) :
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
    exact priced test' u row non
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
end CollatzConjecture.OriginalNativeOwnerAlternatives
