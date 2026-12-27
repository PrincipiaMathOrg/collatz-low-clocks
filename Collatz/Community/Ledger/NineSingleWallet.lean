import Collatz.Community.Ledger.NineSingleTransfers
import Collatz.Community.Ledger.Zero81NestedRank
namespace CollatzConjecture.NineSingleWallet
open NineSingleTransfers TriplingAffineRoute
set_option maxHeartbeats 1500000
theorem paid {r : Entry} (ok : check r=true) (t : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+576*(r.k+r.stride*t))) :
    P (244+576*(r.k+r.stride*t))↔P (9*(244+576*(r.k+r.stride*t))-1) := by
  have pe : value (parent r) t=244+576*(r.k+r.stride*t) := by unfold value parent;dsimp;ring
  obtain ⟨phase,lt,mark,nine⟩:=prices ok t
  apply single ok inv
  intro pos unit
  apply below _ pos unit
  rw [Zero81NestedRank.price303 _ phase ⟨mark,nine⟩,←pe]
  exact (Nat.mul_lt_mul_of_pos_left lt (by decide : 0<81)).trans_le
    (pe ▸ Zero81MarkedTransfers.budget57 (r.k+r.stride*t))

def Removed (b : ℕ) : Prop := ∃ r : Entry, ∃ t,check r=true ∧ b=244+576*(r.k+r.stride*t)

theorem row {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ k, ¬2^8∣56+72*k → TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) ↔
    (∀ k, ¬2^8∣56+72*k → ¬Removed (244+288*k) → TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) := by
  constructor
  · intro all k h _;exact all k h
  · intro narrow k h below
    by_cases has : Removed (244+288*k)
    · obtain ⟨r,t,ok,e⟩:=has;rw [e] at below ⊢;exact paid ok t inv below
    · exact narrow k h has below
#print axioms paid
#print axioms row
end CollatzConjecture.NineSingleWallet
