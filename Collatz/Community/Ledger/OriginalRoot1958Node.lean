import Collatz.Community.Ledger.OriginalRoot1958Contacts
import Collatz.Community.Ledger.Row314CompFiveGraph
namespace CollatzConjecture.OriginalRoot1958Node
open Row314CompFiveData (header)
open Row314CompFiveGraph (book)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Claim)
open Row314AffineTerminals (Terminal)
open OriginalRoot1958Contacts (owner buyer)
open ThreeHeightSixGateCertificates (value)
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

private def hard : Node := ⟨⟨owner,1⟩,10,[],[⟨⟨⟨161938,294912⟩,15,true⟩,none⟩,⟨⟨buyer,11,false⟩,none⟩]⟩
private theorem hit : book.get 1958=some hard := by rfl
theorem claim : header 1958=some ⟨owner,1⟩ := by rfl

theorem identifies {u b : ℕ} (used : Terminal book.get header 1958 u b) (row : b%9216=8146) :
    b=value buyer u := by
  cases used with
  | primitive found mem bare =>
    rw [hit] at found
    cases found
    simp only [hard,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · change (161938+294912*u)%9216=8146 at row
      omega
    · rfl
  | via found mem ref dep member idx tail =>
    rw [hit] at found
    cases found
    simp [hard] at member
#print axioms claim
#print axioms identifies
end CollatzConjecture.OriginalRoot1958Node
