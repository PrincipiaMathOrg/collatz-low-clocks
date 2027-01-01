import Collatz.Community.Ledger.Ray29SignedExponentAnchor
import Collatz.Community.Ledger.Row314SignBudget
import Collatz.Community.Ledger.Row314UnitContacts
namespace CollatzConjecture.Ray29SignedExponentWallet
open Ray29TwoPortSection (buyer)
open Ray29SignedExponentAnchor (Bank source701)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
set_option exponentiation.threshold 12000

private theorem price (t : ℕ) : old (buyer t)=L*buyer t := Row314UnitContacts.price29 t

theorem named_bank {P : ℕ→Prop} {t : ℕ} (below : Below old P (buyer t)) : Bank P (buyer t) := by
  intro s cheaper
  exact below (buyer s) (by unfold buyer; omega) (by unfold buyer; omega)
    (by rw [price,price]; exact Nat.mul_lt_mul_of_pos_left cheaper Row314CriticalOriginal.lp)

theorem anchored {P : ℕ→Prop} (inv : Inv P) (q : ℕ) (hq : 0<q)
    (below : Below old P (source701 q)) :
    (P (source701 q) ↔ P 1) ∧ (P (9*source701 q-1) ↔ P 1) := by
  have both := Ray29SignedExponentAnchor.two_ports inv q hq (named_bank below)
  have cash := Ray29SignedExponentAnchor.final_charge q hq
  have root : P (2^73*q-1) ↔ P 1 := by
    apply Row314SignBudget.all_inputs inv below cash.1
    rw [Row314SignBudget.price.2.2, show old (source701 q)=L*source701 q from price _]
    calc
      _ = L*((3*2^669)*(3*(2^73*q-1)+1)) := by ring
      _ ≤ L*(7*source701 q) := Nat.mul_le_mul_left L cash.2
      _ = _ := by ring
  exact ⟨both.1.trans root,both.2.trans root⟩
end CollatzConjecture.Ray29SignedExponentWallet
