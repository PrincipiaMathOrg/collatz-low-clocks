import Collatz.Community.Ledger.WalletUpperSharpPrice
import Collatz.Community.Ledger.WalletUpperSharpLower
namespace CollatzConjecture.WalletUpperSharpExact
open WalletUpperSharpSpine (Head R)
open WalletSuffixLower (b)
open WalletSuffixKernel (M)
set_option exponentiation.threshold 16000
set_option maxRecDepth 18000
set_option maxHeartbeats 4300000
theorem price {h q w A v : ℕ} (head : Head h q w) (digits : 9*3^h*w=1+2^A*v)
    (gap : 6561*M*3^h<576*2^(h+A)) (large : 1134*M*3^h<b q) : M*v<b q :=by
  have rel : 576*(104+729*q)=729*b q+126 :=by unfold b;ring
  have t:=congrArg (fun z=>576*2^h*M*z) digits
  have id : (576*2^(h+A))*(M*v)+576*M*2^h=(6561*M*3^h)*b q+1134*M*3^h :=by
    calc
      _ = (576*2^h*M)*(1+2^A*v) :=by rw [pow_add];ring
      _ = (576*2^h*M)*(9*3^h*w) :=t.symm
      _ = (9*M*3^h)*(576*(2^h*w)) :=by ring
      _ = (9*M*3^h)*(729*b q+126) :=by rw [←head,rel]
      _ = _ :=by ring
  apply Nat.lt_of_mul_lt_mul_left (a:=576*2^(h+A))
  have stronger := Nat.mul_le_mul_right (b q) (show 6561*M*3^h+1≤576*2^(h+A) by omega)
  rw [Nat.add_mul,Nat.one_mul] at stronger
  exact ((Nat.le_add_right _ _).trans_eq id).trans_lt ((Nat.add_lt_add_left large _).trans_le stronger)

theorem cap (h : ℕ) : let d:=(6561*M*3^h/576).log2+1
    6561*M*3^h<576*2^d ∧ ∀ e,e<d→576*2^e≤6561*M*3^h :=by
  let f:=6561*M*3^h/576
  have good : 0<f :=by
    apply (Nat.le_div_iff_mul_le (by decide : 0<576)).mpr
    have enough : 576≤6561*M :=by decide +kernel
    exact (by simpa using enough.trans (Nat.le_mul_of_pos_right _ (by positivity : 0<3^h)))
  constructor
  · rw [Nat.mul_comm 576];exact (Nat.div_lt_iff_lt_mul (by decide : 0<576)).mp Nat.lt_log2_self
  intro e he
  have le : e≤f.log2 :=by change e<f.log2+1 at he;omega
  have pow:=(Nat.pow_le_pow_right (by decide : (0:ℕ)<2) le).trans (Nat.log2_self_le good.ne')
  rw [Nat.mul_comm 576]
  exact (Nat.le_div_iff_mul_le (by decide : 0<576)).mp pow
#print axioms price
#print axioms cap
end CollatzConjecture.WalletUpperSharpExact
