import Collatz.Community.Ledger.Row314SignedOriginalPortfolio
import Collatz.Community.Ledger.Row314Shared54CompleteClient
import Collatz.Community.Ledger.Row314RunFiveWhole28Single
import Collatz.Community.Ledger.Row314RunFiveWholeExact24

namespace CollatzConjecture.Row314SignedThreeDomains
open Row314SignedOriginalPortfolio (PaidRay covered Buyer)
open Row314ExactRunAddresses (SignedRow d h)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev Original (B : ℕ) := ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
  Row314CommonRank.Below Row314CriticalOriginal.old P B → ThreeLowPairRank.Q P B

private def listed (r : SignedRow) : Bool :=
  decide (r.start % 36028797018963968 = 24711109066504779 ∧ r.step % 36028797018963968 = 0) ||
    (decide (r.start % 8589934592 = 5149247485 ∧ r.step % 8589934592 = 0) ||
      (decide (r.start % 1073741824 = 317409277 ∧ r.step % 1073741824 = 0) || false))

private theorem listed_count : (Row314ExactRunCatalogue.rows.filter listed).length = 116 := by
  decide +kernel

/-- Three original buyer proofs behind the combined catalogue. -/
def payments : List (PaidRay Original) := [
  ⟨24711109066504779, 36028797018963968, fun n {_} inv low => Row314Shared54CompleteClient.raw _ inv n low⟩,
  ⟨5149247485, 8589934592, fun n {_} inv low => Row314RunFiveWhole28Single.pay inv n low⟩,
  ⟨317409277, 1073741824, fun n {_} inv low => Row314RunFiveWholeExact24.pay inv n low⟩]

/-- Each of these 116 distinct signed rows is paid on all its natural cofactors. -/
theorem count : (covered payments).length = 116 := listed_count

theorem original (r : SignedRow) (mem : r ∈ covered payments) (n : ℕ) : Original (Buyer (r.start+r.step*n)) :=
  Row314SignedOriginalPortfolio.original payments r mem n

theorem physical (r : SignedRow) (mem : r ∈ covered payments) {u a b : ℕ}
    (first : 107+729*u=d r*a) (odd : a%2=1) (second : 1+a=h r*(2*b+1)) : Original (Buyer u) :=
  Row314SignedOriginalPortfolio.fromFactors payments r mem first odd second

#print axioms count
#print axioms original
#print axioms physical
end CollatzConjecture.Row314SignedThreeDomains
