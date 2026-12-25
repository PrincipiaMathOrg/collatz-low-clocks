import Collatz.Community.Ledger.B09TritEscape

/-! Two new depth-two progressions with two earlier purchases each. -/
namespace CollatzConjecture.B09SecondSigned
open AdjacentSmoothTransport B09BottomDescent B09TwoReturns
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem case71 (n : ℕ) (paid : Paid P (b9 (71+7776*n))) :
    Q P (b9 (71+7776*n)) := by
  have h := paid (11156635+1207959552*n) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  have l := paid (6275602+679477248*n) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  unfold Q at *
  rw [show b9 (71+7776*n)=21180178+2293235712*n by unfold b9;omega]
  rw [show 9*(11156635+1207959552*n)-1=100409714+2^27*81*n by omega,
      nf inv 27 100409714 81 3578195 387420489 n (by decide +kernel),
      show 11156635+1207959552*n=11156635+2^27*9*n by omega,
      nf inv 27 11156635 9 3578192 387420489 n (by decide +kernel)] at h
  rw [show 9*(6275602+679477248*n)-1=56480417+2^23*729*n by omega,
      nf inv 23 56480417 729 397577 43046721 n (by decide +kernel),
      show 6275602+679477248*n=6275602+2^23*81*n by omega,
      nf inv 23 6275602 81 3578195 387420489 n (by decide +kernel)] at l
  rw [show 9*(21180178+2293235712*n)-1=190621601+2^20*19683*n by omega,
      nf inv 20 190621601 19683 3578192 387420489 n (by decide +kernel),
      show 21180178+2293235712*n=21180178+2^20*2187*n by omega,
      nf inv 20 21180178 2187 397577 43046721 n (by decide +kernel)]
  exact l.symm.trans h.symm

theorem case127207 (n : ℕ) (paid : Paid P (b9 (127207+248832*n))) :
    Q P (b9 (127207+248832*n)) := by
  have h := paid (9880523380+19327352832*n) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  have l := paid (781564843+1528823808*n) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  unfold Q at *
  rw [show b9 (127207+248832*n)=37515112210+73383542784*n by unfold b9;omega]
  rw [show 9*(9880523380+19327352832*n)-1=88924710419+2^31*81*n by omega,
      nf inv 31 88924710419 81 16042615663 31381059609 n (by decide +kernel),
      show 9880523380+19327352832*n=9880523380+2^31*9*n by omega,
      nf inv 31 9880523380 9 594170963 1162261467 n (by decide +kernel)] at h
  rw [show 9*(781564843+1528823808*n)-1=7034083586+2^21*6561*n by omega,
      nf inv 21 7034083586 6561 66018995 129140163 n (by decide +kernel),
      show 781564843+1528823808*n=781564843+2^21*729*n by omega,
      nf inv 21 781564843 729 594170963 1162261467 n (by decide +kernel)] at l
  rw [show 9*(37515112210+73383542784*n)-1=337636009889+2^25*19683*n by omega,
      nf inv 25 337636009889 19683 16042615663 31381059609 n (by decide +kernel),
      show 37515112210+73383542784*n=37515112210+2^25*2187*n by omega,
      nf inv 25 37515112210 2187 66018995 129140163 n (by decide +kernel)]
  exact l.symm.trans h

#print axioms case71
#print axioms case127207
end CollatzConjecture.B09SecondSigned
