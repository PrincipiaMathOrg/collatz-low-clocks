import Collatz.Community.Ledger.WalletHardEntireValues
namespace CollatzConjecture.WalletHardSharpSpine
open Lower16DutyEndpoints (b)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 16000
set_option maxHeartbeats 300000
theorem lower_fit {h t w : ℕ} (deep : R≤h) (head : Head h t w) :
    0<shortcutStep^[R+50] (b t) ∧ M*shortcutStep^[R+50] (b t)<b t :=by
  obtain ⟨g,eg⟩:=Nat.exists_eq_add_of_le deep
  have base : Head R t (2^g*w) :=by
    unfold Head at head ⊢;rw [head,eg,pow_add,Nat.mul_assoc]
  have cap : M*(1+3^(5190+10))<5*2^(28+2*5190) :=
    (Nat.mul_le_mul_right _ OriginalEvenIntervalPrice.magnitude.2.2.2.le).trans_lt (by decide +kernel)
  obtain ⟨x,y,xp,_,xf,_,l,_⟩:=WalletHardEntireValues.values (k:=5190) base cap
  change 0<shortcutStep^[2*5190+78] (b t) ∧ M*shortcutStep^[2*5190+78] (b t)<b t
  rw [l];exact ⟨xp,xf⟩
#print axioms lower_fit
end CollatzConjecture.WalletHardSharpSpine
