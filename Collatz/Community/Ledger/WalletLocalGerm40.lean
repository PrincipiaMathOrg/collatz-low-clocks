import Collatz.Community.Ledger.WalletExactAffineContacts
namespace CollatzConjecture.WalletLocalGermTickets
open AffineMergeChecker WalletExactAffineContacts
set_option maxRecDepth 10000
local notation "T" => shortcutStep
namespace ray40
def b : Aff :=⟨27023769890578,21134460321792⟩
def d1 : Aff :=⟨77740676366934322,60798594969501696⟩
def d2 : Aff :=⟨2547406483193378165554,1992248359960631574528⟩
def R (t : ℕ) : ℕ :=11000161+2^148*t
theorem contact0 (t : ℕ) : T^[27] (b.eval (R t))=T^[48] (d1.eval (R t)) :=
  sound _ _ 11000161 148 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem contact1 (t : ℕ) : T^[199] (d1.nine.eval (R t))=T^[214] (d2.eval (R t)) :=
  sound _ _ 11000161 148 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem contact2 (t : ℕ) : T^[96] (d2.nine.eval (R t))=T^[60] (b.nine.eval (R t)) :=
  sound _ _ 11000161 148 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem grant {P : ℕ→Prop} (inv : ∀ x,P x↔P (T x)) (t : ℕ)
    (q0 : P (d1.eval (R t))↔P (d1.nine.eval (R t)))
    (q1 : P (d2.eval (R t))↔P (d2.nine.eval (R t)))
    : P (b.eval (R t))↔P (b.nine.eval (R t)) :=by
  exact (labels inv (contact0 t)).trans ((q0).trans ((labels inv (contact1 t)).trans ((q1).trans (labels inv (contact2 t)))))
#print axioms grant
end ray40
end CollatzConjecture.WalletLocalGermTickets
