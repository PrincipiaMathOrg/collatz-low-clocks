import Collatz.Community.Ledger.WalletExactAffineContacts
namespace CollatzConjecture.WalletLocalGermTickets
open AffineMergeChecker WalletExactAffineContacts
set_option maxRecDepth 10000
local notation "T" => shortcutStep
namespace ray29_11000161
def b : Aff :=⟨5004055690642,2972033482752⟩
def d1 : Aff :=⟨26206072912323283762,15564440312192434176⟩
def R (t : ℕ) : ℕ :=11000161+2^27*t
theorem contact0 (t : ℕ) : T^[51] (b.eval (R t))=T^[86] (d1.nine.eval (R t)) :=
  sound _ _ 11000161 27 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem contact1 (t : ℕ) : T^[61] (d1.eval (R t))=T^[26] (b.nine.eval (R t)) :=
  sound _ _ 11000161 27 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem grant {P : ℕ→Prop} (inv : ∀ x,P x↔P (T x)) (t : ℕ)
    (q0 : P (d1.eval (R t))↔P (d1.nine.eval (R t)))
    : P (b.eval (R t))↔P (b.nine.eval (R t)) :=by
  exact (labels inv (contact0 t)).trans ((q0.symm).trans (labels inv (contact1 t)))
#print axioms grant
end ray29_11000161
end CollatzConjecture.WalletLocalGermTickets
