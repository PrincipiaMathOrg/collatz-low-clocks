import Collatz.Community.Ledger.WalletWholeZeroCell
namespace CollatzConjecture.WalletWholePairZero
open WalletWholeH1 (b low high)
open WalletSuffixKernel (M)
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
set_option maxRecDepth 6500
set_option maxHeartbeats 550000
set_option exponentiation.threshold 10000
theorem front {q : ℕ} (head : 1024∣81*low q+266) :
    ∃ z,1024*z=81*low q+266 ∧ shortcutStep^[16] (b q)=z ∧ shortcutStep^[16] (9*b q-1)=z :=by
  obtain ⟨j,pre⟩:=head
  have align : 1024∣81*(low q+1002):=⟨j+79,by omega⟩
  obtain ⟨k,ok⟩:=(show Nat.Coprime 1024 81 by decide).dvd_of_dvd_mul_left align
  let t:=low q/1024
  have l : low q=22+2^10*t:=by dsimp [t];omega
  have link : high q+28=9*low q:=by dsimp [high,low];omega
  have h : high q=170+2^10*(9*t):=by omega
  have ll : shortcutStep^[10] (low q)=2+81*t:=by rw [l,shortcutIterate_add_pow];rfl
  have hh : shortcutStep^[10] (high q)=2+81*t:=by
    rw [h,shortcutIterate_add_pow,show shortcutStep^[10] 170=2 by decide +kernel,
        show shortcutSlope 10 170=9 by decide +kernel];ring
  have shape : 1024*(2+81*t)=81*low q+266:=by omega
  exact ⟨2+81*t,shape,join (j:=6) (k:=10) (x:=b q) (y:=low q) (z:=2+81*t) (baseSix q).1 ll,
    join (j:=6) (k:=10) (x:=9*b q-1) (y:=high q) (z:=2+81*t) (baseSix q).2 hh⟩
end CollatzConjecture.WalletWholePairZero
