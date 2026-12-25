import Collatz.Community.Ledger.Row314B08GateFourInterior

namespace CollatzConjecture.Row314B08EarlierPort

open Axis36OddGate (Agree B N Helpers gate35)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion buyer_price helpers35 live35)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
set_option autoImplicit false

/-- Both exposed B08 ports are compared at their own earlier original buyer. -/
def Return (v w : ℕ) : Prop :=
  (ShortcutMeets (N v) (N w) ∧ ShortcutMeets (9*N v+2) (9*N w+2)) ∨
  (ShortcutMeets (N v) (9*N w+2) ∧ ShortcutMeets (9*N v+2) (N w))

theorem earlier_price (excluded : BuyerExclusion) {w v : ℕ} (less : w < v) :
    old (buyer w) < old (buyer v) := by
  rw [show old (buyer w) = L*buyer w from buyer_price _ (live35 _) (excluded _),
      show old (buyer v) = L*buyer v from buyer_price _ (live35 _) (excluded _)]
  exact Nat.mul_lt_mul_of_pos_left (by unfold buyer B; omega) Row314CriticalOriginal.lp

/-- The original Below hypothesis at the later buyer supplies the entire earlier comparison,
including the three sibling helpers required to expose its two ports. -/
theorem earlier_ports (excluded : BuyerExclusion) {w v : ℕ} (less : w < v)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer v)) :
    P (N w) ↔ P (9*N w+2) := by
  have lt := earlier_price excluded less
  have prev : Below old P (buyer w) := by
    intro c pos residue price
    exact below c pos residue (price.trans lt)
  apply (gate35 inv w (helpers35 excluded w prev)).mp
  exact below (buyer w) (by unfold buyer B; omega) (by unfold buyer B; omega) lt

theorem original (excluded : BuyerExclusion) {v w : ℕ} (less : w < v) (paths : Return v w)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer v)) :
    Agree P (buyer v) := by
  have donor := earlier_ports excluded less inv below
  apply (gate35 inv v (helpers35 excluded v below)).mpr
  rcases paths with ⟨lower,upper⟩ | ⟨lower,upper⟩
  · exact (lower.label inv).trans (donor.trans (upper.label inv).symm)
  · exact (lower.label inv).trans (donor.symm.trans (upper.label inv).symm)

#print axioms earlier_price
#print axioms earlier_ports
#print axioms original
end CollatzConjecture.Row314B08EarlierPort
