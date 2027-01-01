import Collatz.Community.Ledger.OneFamilySparseSourceTransport
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

namespace CollatzConjecture.OneFamilySparseSourcePrice

open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open OneFamilySparseSourceTransport

theorem issued_by_contact {r : RequestRay} {t n p q : ℕ}
    (mem : r ∈ paperRequests) (stride : 0 < r.parentStride)
    (admissible : parent r t % 144 = 10)
    (smaller : source r t ≤ n)
    (room : Nat.size (source r t) + q ≤ Nat.size n + p)
    (initial : ∀ j ≤ p, source r t ≤ walk j (source r t))
    (contact : walk p (source r t) = walk q n)
    (issuer : drops n (Nat.size n) n = false) : S (parent r t) :=
  sparse_of_request mem stride admissible (retained_of_contact smaller room initial contact issuer)

theorem strictly_earlier {b d : ℕ} (lt : d < b) (issued : S b → S d) : V d < V b := by
  by_cases onB : S b
  · calc V d = d := rank_at_sparse (issued onB)
         _ < b := lt
         _ = V b := (rank_at_sparse onB).symm
  · change ¬ sparse Nat.size paperRequests b = true at onB
    have original : V b = 9*196609*b := by simp [V,rank,onB]
    rw [original]
    unfold V rank
    split <;> omega

theorem comparison {b d : ℕ} {P : ℕ → Prop} (pos : 0 < d) (admissible : d%9 = 1)
    (lt : d < b) (issued : S b → S d) (below : TriplingAgreementBelowWith V P b) :
    Q P d :=
  below d pos admissible (strictly_earlier lt issued)

end CollatzConjecture.OneFamilySparseSourcePrice
#print axioms CollatzConjecture.OneFamilySparseSourcePrice.issued_by_contact
#print axioms CollatzConjecture.OneFamilySparseSourcePrice.comparison
