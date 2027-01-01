import Collatz.Community.Ledger.WalletHardSharpSpine
namespace CollatzConjecture.WalletHardSharpUpper
open WalletHardSharpSpine (Head C P delta R a)
open Lower16DutyEndpoints (b)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 18000
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
theorem choose {h seed w : ℕ} (head : Head h seed w) (m : ℕ) (odd : Odd m) (A : ℕ) :
    ∃ r<2^A,∀ n,let t:=seed+2^h*m*(r+2^A*n)
      ∃ x v,Head h t x ∧ 3^h*x=1+2^A*v :=by
  have ap : 0<a seed :=by dsimp [a,Lower16DutyEndpoints.X];omega
  have wp : 0<w :=by rw [head] at ap;exact Nat.pos_of_mul_pos_left ap
  have cp : 0<3^h*w :=Nat.mul_pos (by positivity) wp
  have os : Odd (3^h*3^44*m) :=(((show Odd (3:ℕ) by decide).pow (n:=h)).mul (show Odd (3^44:ℕ) by decide +kernel)).mul odd
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (3^h*w-1) (3^h*3^44*m) A os
  refine ⟨r,rb,?_⟩
  intro n
  let i:=r+2^A*n
  let t:=seed+2^h*m*i
  let x:=w+3^44*m*i
  let v:=u+(3^h*3^44*m)*n
  have newhead : Head h t x :=by unfold Head at head ⊢;dsimp [t,x];rw [WalletHardSharpSpine.affine,head];ring
  refine ⟨x,v,newhead,?_⟩
  change 3^h*(w+3^44*m*i)=1+2^A*(u+3^h*3^44*m*n)
  rw [←all n,Nat.mul_add,show 3^h*(3^44*m*i)=(3^h*3^44*m)*i by ring];dsimp [i];omega
theorem cap {h t w A v : ℕ} (deep : R≤h) (head : Head h t w) (digit : 3^h*w=1+2^A*v) :
    shortcutStep^[h+A+50] (9*b t-1)=v ∧ 0<v :=by
  have two : 2≤h :=(by decide : 2≤R).trans deep
  constructor
  · rw [show h+A+50=A+(h+50) by omega,Function.iterate_add_apply,WalletHardSharpSpine.upper_form two head,
      digit,show 1+2^A*v-1=2^A*v by omega,Lower16DoublePurchase.halves]
  have wp : 0<w :=by
    have ap : 0<a t :=by dsimp [a,Lower16DutyEndpoints.X];omega
    rw [head] at ap;exact Nat.pos_of_mul_pos_left ap
  have pow := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) two
  have l:=(Nat.le_mul_of_pos_right (3^h) wp)
  by_contra! zero;rw [show v=0 by omega,Nat.mul_zero] at digit;omega
private theorem cancel {K J x B c e : ℕ} (eq : K*x+c=J*B+e) (diff : J<K) (big : e<B) : x<B :=by
  apply Nat.lt_of_mul_lt_mul_left (a:=K)
  have step:=Nat.mul_le_mul_right B (show J+1≤K by omega)
  rw [Nat.add_mul,Nat.one_mul] at step
  exact ((Nat.le_add_right _ _).trans_eq eq).trans_lt ((Nat.add_lt_add_left big _).trans_le step)
theorem price {h t w A v : ℕ} (head : Head h t w) (digit : 3^h*w=1+2^A*v)
    (gap : P*M*3^h<C*2^(h+A)) (big : delta*M*3^h<b t) : M*v<b t :=by
  apply cancel (K:=C*2^(h+A)) (J:=P*M*3^h) (c:=C*M*2^h) (e:=delta*M*3^h) _ gap big
  calc
    _ = (C*M*2^h)*(1+2^A*v) :=by rw [pow_add];ring
    _ = (C*M*2^h)*(3^h*w) :=by rw [digit]
    _ = (M*3^h)*(C*(2^h*w)) :=by ring
    _ = (M*3^h)*(P*b t+delta) :=by rw [←head,WalletHardSharpSpine.link]
    _ = _ :=by ring
theorem all_price {h t w A v : ℕ} (head : Head h t w) (digit : 3^h*w=1+2^A*v)
    (gap : M*3^h<5*2^(h+A)) : M*v<b t :=by
  have f : 5*a t≤b t :=by have :=(Lower16DutyCutoff.range t).1;dsimp [a,Lower16DutyEndpoints.X] at *;omega
  have bp : 0<b t :=(WalletHardSharpSpine.large t).1
  apply Nat.lt_of_mul_lt_mul_left (a:=5*2^(h+A))
  calc
    _ = (5*M*2^h)*(2^A*v) :=by rw [pow_add];ring
    _ ≤ (5*M*2^h)*(3^h*w) :=Nat.mul_le_mul_left _ (by omega)
    _ = (M*3^h)*(5*a t) :=by rw [head];ring
    _ ≤ (M*3^h)*b t :=Nat.mul_le_mul_left _ f
    _ < _ :=Nat.mul_lt_mul_of_pos_right gap bp
#print axioms choose
#print axioms price
#print axioms all_price
end CollatzConjecture.WalletHardSharpUpper
