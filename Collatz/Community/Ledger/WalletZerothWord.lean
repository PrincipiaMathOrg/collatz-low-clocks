import Collatz.Community.Ledger.WalletScaledSignedLift
namespace CollatzConjecture.WalletZerothWord
open WalletMatchedCycles (follow)
local notation "T" => shortcutStep

structure Word (e H N : ℕ) : Prop where
  lower : follow ((3:ℤ)^e) H (-(N:ℤ))=((3:ℤ)^e,e+82)
  upper : follow ((3:ℤ)^e) H (-9*(N:ℤ)-3^e)=(-(3:ℤ)^e,e+237)
  fixed : follow ((3:ℤ)^e) 1 (-(3:ℤ)^e)=(-(3:ℤ)^e,1)

theorem arms {e H N c V t : ℕ} (word : Word e H N) (pos : 0<c)
    (datum : 3^e*c+N=2^(H+t)*V) :
    T^[H] c=1+3^82*(2^t*V) ∧ T^[H+t] (9*c-1)+1=3^(239+t)*V :=by
  have odd : Odd ((3:ℕ)^e) := Odd.pow (by decide : Odd (3:ℕ))
  have Q : (↑((3:ℕ)^e):ℤ)=(3:ℤ)^e :=by norm_cast
  have nz : (3:ℤ)^e≠0:=pow_ne_zero _ (by decide)
  have line : (3:ℤ)^e*c+N=2^(H+t)*(V:ℤ) :=by exact_mod_cast datum
  have lo : (↑((3:ℕ)^e):ℤ)*(c:ℤ)= -(N:ℤ)+2^H*(2^t*(V:ℤ)) :=by
    rw [Q]; rw [pow_add] at line; linarith only [line]
  have up : (↑((3:ℕ)^e):ℤ)*((9*c-1:ℕ):ℤ) =
      (-9*(N:ℤ)-(3:ℤ)^e)+2^(H+t)*(9*(V:ℤ)) :=by
    rw [Q,Nat.cast_sub (by omega : 1≤9*c)];push_cast;linarith only [line]
  have low:=WalletScaledSignedLift.physical odd lo
  have high:=WalletScaledSignedLift.physical odd up
  have ld:=word.lower
  have ud : follow ((3:ℤ)^e) (H+t) (-9*(N:ℤ)-3^e)=(-(3:ℤ)^e,e+237+t) :=by
    simpa only [one_mul] using WalletMatchedReturn.periodic word.upper word.fixed t
  rw [Q,ld] at low
  rw [Q,ud] at high
  simp only [Prod.fst,Prod.snd] at low high
  constructor
  · have h : ((T^[H] c):ℤ)=1+3^82*(2^t*(V:ℤ)) :=by
      apply mul_left_cancel₀ nz
      rw [low,pow_add];ring
    exact_mod_cast h
  · have h : ((T^[H+t] (9*c-1)):ℤ)+1=3^(239+t)*(V:ℤ) :=by
      apply mul_left_cancel₀ nz
      rw [mul_add,high,pow_add (3:ℤ) (e+237) t,pow_add (3:ℤ) e 237,pow_add (3:ℤ) 239 t]
      ring
    exact_mod_cast h
#print axioms arms
end CollatzConjecture.WalletZerothWord
