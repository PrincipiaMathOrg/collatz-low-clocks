import Collatz.Community.Ledger.WalletExactAffineContacts
namespace CollatzConjecture.WalletLocalGermTickets
open AffineMergeChecker WalletExactAffineContacts
set_option maxRecDepth 10000
local notation "T" => shortcutStep
namespace ray29_3
def b : Aff :=⟨5004055690642,2972033482752⟩
def d1 : Aff :=⟨545959848845758258,324259173170675712⟩
def R (t : ℕ) : ℕ :=3+2^83*t
theorem contact0 (t : ℕ) : T^[107] (b.eval (R t))=T^[138] (d1.nine.eval (R t)) :=
  sound _ _ 3 83 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem contact1 (t : ℕ) : T^[92] (d1.eval (R t))=T^[61] (b.nine.eval (R t)) :=
  sound _ _ 3 83 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem grant {P : ℕ→Prop} (inv : ∀ x,P x↔P (T x)) (t : ℕ)
    (q0 : P (d1.eval (R t))↔P (d1.nine.eval (R t)))
    : P (b.eval (R t))↔P (b.nine.eval (R t)) :=by
  exact (labels inv (contact0 t)).trans ((q0.symm).trans (labels inv (contact1 t)))
#print axioms grant
end ray29_3
end CollatzConjecture.WalletLocalGermTickets
