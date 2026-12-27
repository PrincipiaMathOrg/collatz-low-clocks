import Collatz.Community.Ledger.WalletRayFortyTwoForms
import Collatz.Community.Ledger.WalletWholeZeroCell
namespace CollatzConjecture.WalletRayFortyZero
open WalletRayFortyTwoForms (B n)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 8500
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
def Hit (R : ℕ):=2^2125∣9*n R+20
theorem front {R : ℕ} (head : 64∣9*n R+20) :
    ∃ z,64*z=9*n R+20 ∧ shortcutStep^[36] (B R)=z ∧ shortcutStep^[36] (9*B R-1)=z :=by
  obtain ⟨j,jp⟩:=head
  have div : 64∣9*(n R+52):=⟨j+7,by omega⟩
  obtain ⟨k,ok⟩:=(show Nat.Coprime 64 9 by decide).dvd_of_dvd_mul_left div
  let w:=n R/64
  have lo : n R=12+2^6*w:=by dsimp [w];omega
  have hi : 3*n R-4=32+2^6*(3*w):=by omega
  have l : shortcutStep^[6] (n R)=2+9*w:=by rw [lo,shortcutIterate_add_pow];rfl
  have h : shortcutStep^[6] (3*n R-4)=2+9*w:=by
    rw [hi,shortcutIterate_add_pow,show shortcutStep^[6] 32=2 by decide +kernel,show shortcutSlope 6 32=3 by decide +kernel];ring
  obtain ⟨base,other⟩:=WalletRayFortyTwoForms.raw R
  have shape : 64*(2+9*w)=9*n R+20:=by omega
  exact ⟨2+9*w,shape,WalletWholePairZero.join (j:=30) (k:=6) (x:=B R) (y:=n R) (z:=2+9*w) base l,
    WalletWholePairZero.join (j:=30) (k:=6) (x:=9*B R-1) (y:=3*n R-4) (z:=2+9*w) other h⟩
theorem mandatory (R : ℕ) (digit : R%64=13) :
    shortcutStep^[36] (B R)=shortcutStep^[36] (9*B R-1) :=by
  obtain ⟨_,_,l,r⟩:=front (R:=R) (by refine ⟨(9*n R+20)/64,?_⟩;dsimp [n];omega)
  exact l.trans r.symm
end CollatzConjecture.WalletRayFortyZero
