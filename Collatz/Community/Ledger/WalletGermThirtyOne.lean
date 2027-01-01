import Collatz.Community.Ledger.WalletExactAffineContacts
namespace CollatzConjecture.WalletLocalGermTickets
open AffineMergeChecker WalletExactAffineContacts
set_option maxRecDepth 10000
local notation "T" => shortcutStep
namespace ray40wide
def b : Aff :=⟨27023769890578,21134460321792⟩
def d1 : Aff :=⟨3821109724810095708466,2988372539940947361792⟩
def d2 : Aff :=⟨13586167910438907187762,10625324586456701730816⟩
def R (t : ℕ) : ℕ :=11000161+2^31*t
theorem contact0 (t : ℕ) : T^[27] (b.eval (R t))=T^[62] (d1.nine.eval (R t)) :=
  sound _ _ 11000161 31 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem contact1 (t : ℕ) : T^[96] (d1.eval (R t))=T^[101] (d2.nine.eval (R t)) :=
  sound _ _ 11000161 31 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem contact2 (t : ℕ) : T^[100] (d2.eval (R t))=T^[60] (b.nine.eval (R t)) :=
  sound _ _ 11000161 31 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) t
theorem grant {P : ℕ→Prop} (inv : ∀ x,P x↔P (T x)) (t : ℕ)
    (q0 : P (d1.eval (R t))↔P (d1.nine.eval (R t)))
    (q1 : P (d2.eval (R t))↔P (d2.nine.eval (R t)))
    : P (b.eval (R t))↔P (b.nine.eval (R t)) :=by
  exact (labels inv (contact0 t)).trans (q0.symm.trans ((labels inv (contact1 t)).trans (q1.symm.trans (labels inv (contact2 t)))))
#print axioms grant
end ray40wide
end CollatzConjecture.WalletLocalGermTickets
