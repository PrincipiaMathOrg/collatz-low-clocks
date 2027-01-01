import Collatz.Community.Ledger.B09OddReturn
import Collatz.Community.Ledger.B09TritEscape

/-! The entire eight-bit signed entrance at depth one is settled by a single earlier row. -/
namespace CollatzConjecture.B09FirstSigned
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

omit inv in
theorem index {j g q : ℕ}
    (scale : 48341+59049*j=2*q) (run : 9*q+1=8*g)
    (entry : 256 ∣ 9*g+25) : ∃ n, j=3969+4096*n := by
  obtain ⟨t,ht⟩ := entry
  have eq : 4782969*j+3916039=4096*t := by
    calc
      _ = 81*(48341+59049*j)+418 := by ring
      _ = 18*(9*q+1)+400 := by rw [scale];ring
      _ = 16*(9*g+25) := by rw [run];ring
      _ = 4096*t := by rw [ht];ring
  have aux := congrArg (fun v : ℕ => 3785*v) eq
  change 3785*(4782969*j+3916039)=3785*(4096*t) at aux
  have res : j+4096*(4419809*j+3618704)=3969+4096*(3785*t) := by
    calc
      _ = 3785*(4782969*j+3916039)+3969 := by ring
      _ = _ := by rw [aux];ring
  have hj : 4419809*j+3618704 ≤ 3785*t := by
    by_contra! h
    have low := Nat.mul_le_mul_left 4096 h
    clear * - low res
    omega
  exact ⟨3785*t-(4419809*j+3618704), by rw [Nat.mul_sub];clear * - res;omega⟩
  
theorem close {j g q : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2*q) (run : 9*q+1=8*g)
    (entry : 256 ∣ 9*g+25) : Q P (b9 j) := by
  obtain ⟨n,rfl⟩ := index scale run entry
  have w : g=131857775+2^8*531441*n := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<16 by decide)
    calc
      _ = 2*(9*q+1) := by rw [run];ring
      _ = 9*(48341+59049*(3969+4096*n))+2 := by rw [scale];ring
      _ = _ := by ring
  have h := B09OddReturn.at_depth inv (q:=q) (g:=g) (b:=1) paid scale run
  apply h.mpr
  clear scale run entry h
  have p := paid (987817915+1019215872*n) (by omega) (by unfold Bottom;omega)
    (by unfold b9;omega)
  unfold Q at *
  rw [show 9*(987817915+1019215872*n)-1=8890361234+2^22*2187*n by omega,
      show 987817915+1019215872*n=987817915+2^22*243*n by omega,
      nf inv 22 987817915 243 375485620 387420489 n (by decide +kernel),
      nf inv 22 8890361234 2187 375485618 387420489 n (by decide +kernel)] at p
  rw [show 9*g-1=1186719974+2^8*4782969*n by clear * - w;omega,
      w,
      nf inv 8 131857775 531441 375485620 387420489 n (by decide +kernel),
      nf inv 8 1186719974 4782969 375485618 387420489 n (by decide +kernel)]
  exact p

#print axioms close
end CollatzConjecture.B09FirstSigned
