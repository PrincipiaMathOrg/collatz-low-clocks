import Collatz.Community.Ledger.WalletExactAffineContacts
namespace CollatzConjecture.WalletLocalGermTickets
open AffineMergeChecker WalletExactAffineContacts
set_option maxRecDepth 10000
local notation "T" => shortcutStep
namespace ray29_1841
def b : Aff :=⟨5004055690642,2972033482752⟩
def d1 : Aff :=⟨64779416608628530,38474110879137792⟩
def R (t : ℕ) : ℕ :=1841+2^120*t
theorem contact0 (t : ℕ) : T^[130] (b.eval (R t))=T^[150] (d1.nine.eval (R t)) :=
  sound _ _ 1841 120 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem contact1 (t : ℕ) : T^[164] (d1.eval (R t))=T^[144] (b.nine.eval (R t)) :=
  sound _ _ 1841 120 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem grant {P : ℕ→Prop} (inv : ∀ x,P x↔P (T x)) (t : ℕ)
    (q0 : P (d1.eval (R t))↔P (d1.nine.eval (R t)))
    : P (b.eval (R t))↔P (b.nine.eval (R t)) :=by
  exact (labels inv (contact0 t)).trans ((q0.symm).trans (labels inv (contact1 t)))
#print axioms grant
end ray29_1841
end CollatzConjecture.WalletLocalGermTickets
