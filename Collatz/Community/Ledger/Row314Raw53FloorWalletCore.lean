import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53FloorWallet
open Row314DirectAffineCoupons (Form stock cut val val_cut)

def Funded (d : Form) : Prop := ∀ k, stock (val d k) = val d k

theorem subray {a : Form} (wallet : Funded a) (r m : ℕ) : Funded (cut a r m) := by
  intro k
  rw [val_cut]
  exact wallet _

#print axioms subray
end CollatzConjecture.Row314Raw53FloorWallet
