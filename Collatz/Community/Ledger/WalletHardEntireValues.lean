import Collatz.Community.Ledger.WalletHardDonorWords
namespace CollatzConjecture.WalletHardEntireValues
open Lower16DutyEndpoints (b)
open WalletHardSharpSpine (Head a)
open WalletHardDonorBase (donor)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 23000
set_option maxRecDepth 25000
set_option maxHeartbeats 450000
theorem five (t : ℕ) : 5*a t≤b t :=by
  dsimp [a,b,Lower16DutyEndpoints.X,Lower16DutyEndpoints.z,Lower16SiblingPaths.B,NativeUpperPathAPI.value];omega
theorem values {k t w c : ℕ} (head : Head (28+2*k) t w)
    (cash : c*(1+3^(k+10))<5*2^(28+2*k)) :
    ∃ x y,0<x ∧ 0<y ∧ c*x<b t ∧ c*y<b t ∧
      shortcutStep^[2*k+78] (b t)=x ∧ shortcutStep^[2*k+97] (9*donor t-1)=y :=by
  have wp : 0<w :=by
    have ap : 0<a t :=by dsimp [a,Lower16DutyEndpoints.X];omega
    unfold Head at head;rw [head] at ap;exact Nat.pos_of_mul_pos_left ap
  obtain ⟨l,u⟩:=WalletHardDonorWords.even_shapes head
  have room : 5*(2^(28+2*k)*w)≤b t :=head ▸ five t
  let y:=1+3^(k+7)*w
  let x:=1+27*(3^(k+7)*w)
  have fit : c*x<b t :=by
    calc
      _ ≤ c*((1+3^(k+10))*w) :=by
        apply Nat.mul_le_mul_left
        dsimp [x];rw [Nat.add_mul,Nat.one_mul,show k+10=(k+7)+3 by omega,pow_add 3 (k+7) 3,
          show 3^(k+7)*3^3*w=27*(3^(k+7)*w) by ring];omega
      _ = (c*(1+3^(k+10)))*w :=by ring
      _ < (5*2^(28+2*k))*w :=Nat.mul_lt_mul_of_pos_right cash wp
      _ ≤ _ :=by simpa only [Nat.mul_assoc] using room
  exact ⟨x,y,by dsimp [x];omega,by dsimp [y];omega,fit,
    (Nat.mul_le_mul_left c (show y≤x by dsimp [x,y];omega)).trans_lt fit,l,u⟩
theorem rate_bound : M*(1+3^(5100+10))<5*2^(28+2*5100) :=
  (Nat.mul_le_mul_right _ OriginalEvenIntervalPrice.magnitude.2.2.2.le).trans_lt (by decide +kernel)
theorem gap_bound : (2^4096*196609)*(1+3^(9877+10))<5*2^(28+2*9877) :=by decide +kernel
#print axioms values
#print axioms rate_bound
#print axioms gap_bound
end CollatzConjecture.WalletHardEntireValues
