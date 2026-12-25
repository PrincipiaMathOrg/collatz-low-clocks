import Collatz.Community.Ledger.OneFamilyNominalIssuerPrice

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilyIssuerPayment OneFamilySparseIssuerLabels

/-- The four endpoints are the actual buyer, its upper port, its nominal issuer and 1.
The constant index 1 licenses physical and interval edges without a filing assumption. -/
def Physical (f : Filing) (k : ℕ) :=
  let B := buyer f k
  let Y := issuer f k
  (Evidence B 1 B 1 ∧ Evidence B 1 (9*B-1) Y) ∨
  (Evidence B 1 B Y ∧ Evidence B 1 (9*B-1) 1)

theorem local_interval (f : Filing) (a s k : ℕ) (pos : 0 < a)
    (base : 196609*a ≤ f.b) (stride : 196609*s ≤ f.t) :
    Evidence (buyer f k) 1 (a+s*k) 1 := by
    apply Evidence.interval _ (by omega)
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right _ stride)

theorem original (f : Filing) (k : ℕ) (paths : Physical f k) (c : Receipt)
    (checked : OneFamilyIssuerPayment.checked f c = true) (readout : reads c k)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer f k)) : Q P (buyer f k) := by
  have live : drops 1 (Nat.size 1) 1 = false := by decide +kernel
  have price := OneFamilyNominalIssuerPrice.funded_issuer f c checked k readout inv below
  change P (buyer f k) ↔ P (9*buyer f k-1)
  rcases paths with ⟨left,right⟩ | ⟨left,right⟩
  · exact (label left inv live below).trans (price.symm.trans (label right inv live below).symm)
  · exact (label left inv live below).trans (price.trans (label right inv live below).symm)

#print axioms local_interval
#print axioms original
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
