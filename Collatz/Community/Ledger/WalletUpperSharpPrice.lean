import Collatz.Community.Ledger.WalletUpperSharpSpine
namespace CollatzConjecture.WalletUpperSharpPrice
open WalletUpperSharpSpine (Head R)
open WalletSuffixLower (b)
open WalletSuffixKernel (M)
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 16000
set_option maxRecDepth 20000
theorem buy {h q w A v : ℕ} (head : Head h q w) (deep : R≤h)
    (digits : 9*3^h*w=1+2^A*v) (price : 12*M*3^h<2^(h+A)) :
    0<shortcutStep^[R+6] (b q) ∧ M*shortcutStep^[R+6] (b q)<b q ∧
    shortcutStep^[h+A+6] (9*b q-1)=v ∧ 0<v ∧ M*v<b q :=by
  obtain ⟨pl,cl⟩:=WalletUpperSharpSpine.lower_fit deep head
  have period : shortcutStep^[h+A+6] (9*b q-1)=v :=by
    rw [show h+A+6=A+(h+6) by omega,Function.iterate_add_apply,WalletUpperSharpSpine.upper_form head,
      digits,show 1+2^A*v-1=2^A*v by omega,Lower16DoublePurchase.halves]
  have wp : 0<w :=by by_contra! z;unfold Head at head;rw [show w=0 by omega,Nat.mul_zero] at head;omega
  have vp : 0<v :=by
    have pos : 0<3^h*w :=Nat.mul_pos (by positivity) wp
    rw [Nat.mul_assoc] at digits
    by_contra! z;rw [show v=0 by omega,Nat.mul_zero] at digits;omega
  have cap : 3*(2^h*w)≤4*b q :=by rw [←head];unfold b;omega
  have wf : 2^A*v≤9*3^h*w :=by omega
  refine ⟨pl,cl,period,vp,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(h+A))
  calc
    _ = (M*2^h)*(2^A*v) :=by rw [pow_add];ring
    _ ≤ (M*2^h)*(9*3^h*w) :=Nat.mul_le_mul_left _ wf
    _ = (3*M*3^h)*(3*(2^h*w)) :=by ring
    _ ≤ (3*M*3^h)*(4*b q) :=Nat.mul_le_mul_left _ cap
    _ = (12*M*3^h)*b q :=by ring
    _ < _ :=Nat.mul_lt_mul_of_pos_right price (by unfold b;omega)

theorem starts (h : ℕ) : ∃r<2^h,∀ n,∃w,Head h (r+2^h*n) w :=by
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue 104 729 h (by decide)
  exact ⟨r,rb,fun n=>⟨u+729*n,all n⟩⟩

theorem choose {h seed w : ℕ} (head : Head h seed w) (m : ℕ) (odd : Odd m) (A : ℕ) :
    ∃ r<2^A,∀ n,let q:=seed+2^h*m*(r+2^A*n)
      ∃ x v,Head h q x ∧ 9*3^h*x=1+2^A*v :=by
  have wp : 0<w :=by by_contra! z;unfold Head at head;rw [show w=0 by omega,Nat.mul_zero] at head;omega
  let c:=9*3^h
  have cp : 0<c*w :=by dsimp [c];positivity
  have ao : Odd (c*729*m) :=(((show Odd (9:ℕ) by decide).mul ((show Odd (3:ℕ) by decide).pow (n:=h))).mul (show Odd (729:ℕ) by decide)).mul odd
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (c*w-1) (c*729*m) A ao
  refine ⟨r,rb,?_⟩
  intro n
  let p:=r+2^A*n
  let q:=seed+2^h*m*p
  let x:=w+729*m*p
  let v:=u+(c*729*m)*n
  have newhead : Head h q x :=by unfold Head at head ⊢;dsimp [q,x];rw [Nat.mul_add,←Nat.add_assoc,head];ring
  have eq : 9*3^h*x=1+2^A*v :=by
    change c*(w+729*m*p)=1+2^A*(u+c*729*m*n)
    rw [←all n,Nat.mul_add,show c*(729*m*p)=(c*729*m)*p by ring];dsimp [p];omega
  exact ⟨x,v,newhead,eq⟩
theorem extension {h seed w : ℕ} (head : Head h seed w) (m : ℕ) (odd : Odd m)
    (deep : R≤h) (A : ℕ) (price : 12*M*3^h<2^(h+A)) : ∃ r<2^A,∀ n,
    let q:=seed+2^h*m*(r+2^A*n)
    0<shortcutStep^[R+6] (b q) ∧ M*shortcutStep^[R+6] (b q)<b q ∧
      0<shortcutStep^[h+A+6] (9*b q-1) ∧ M*shortcutStep^[h+A+6] (9*b q-1)<b q :=by
  obtain ⟨r,rb,all⟩:=choose head m odd A
  refine ⟨r,rb,?_⟩
  intro n
  obtain ⟨x,v,newhead,digits⟩:=all n
  obtain ⟨pl,cl,eq,pu,cu⟩:=buy newhead deep digits price
  exact ⟨pl,cl,eq ▸ pu,eq ▸ cu⟩
#print axioms starts
#print axioms buy
#print axioms extension
end CollatzConjecture.WalletUpperSharpPrice
