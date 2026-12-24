import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
namespace CollatzConjecture.WalletPoleAffineWord
open ThreeHeightSixGateCertificates (Form value endpoint)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
structure Code where
  clock : ℕ
  q : ℕ
  a : ℕ
  root : ℕ
  image : ℕ

def Valid (c : Code) : Prop :=
  c.root<2^c.clock ∧ Nat.Coprime (2^c.clock) c.q ∧
  c.q*c.root+c.a=2^c.clock*c.image ∧
  endpoint ⟨c.root,2^c.clock⟩ c.clock=⟨c.image,c.q⟩
instance (c : Code) : Decidable (Valid c) := by unfold Valid;infer_instance
theorem evaluate {c : Code} (v : Valid c) {x y : ℕ} (eqn : c.q*x+c.a=2^c.clock*y) :
    shortcutStep^[c.clock] x=y := by
  obtain ⟨bound,cp,base,word⟩:=v
  have same : c.q*x+c.a ≡ c.q*c.root+c.a [MOD 2^c.clock] := by
    rw [eqn,base];simp [Nat.ModEq]
  have re : x ≡ c.root [MOD 2^c.clock] := Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' c.a same)
  have dec := Nat.mod_add_div x (2^c.clock)
  rw [show x%2^c.clock=c.root by simpa [Nat.ModEq,Nat.mod_eq_of_lt bound] using re] at dec
  let z:=x/2^c.clock
  have dx : x=c.root+2^c.clock*z := dec.symm
  have dest : 2^c.clock*(c.image+c.q*z)=2^c.clock*y := calc
    _ = (2^c.clock*c.image)+c.q*(2^c.clock*z) := by ring
    _ = c.q*x+c.a := by rw [←base,dx];ring
    _ = _ := eqn
  have reach := congrArg (fun f=>value f z) word
  rw [←endpoint_value _ _ _ (dvd_refl _)] at reach
  change shortcutStep^[c.clock] (c.root+2^c.clock*z)=c.image+c.q*z at reach
  rw [←dx] at reach
  exact reach.trans (Nat.eq_of_mul_eq_mul_left (by positivity) dest)

private theorem run (j x : ℕ) (xp : 0<x) :
    shortcutStep^[j] (2^j*x-1)=3^j*x-1 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    let y:=2^j*x
    have yp : 0<y := Nat.mul_pos (pow_pos (by decide) _) xp
    have odd : ¬Even (2*y-1) :=by rw [Nat.even_iff];omega
    have step : shortcutStep (2*y-1)=3*y-1 :=by simp only [shortcutStep,if_neg odd];omega
    rw [show 2^(j+1)*x=2*y by dsimp [y];ring,Function.iterate_succ_apply,step,
      show 3*y=2^j*(3*x) by dsimp [y];ring,ih _ (by omega)]
    ring_nf

theorem bridge (k i j w D B : ℕ) (wp : 0<w)
    (lo : shortcutStep^[i] (3^k*w-1)=B)
    (hi : shortcutStep^[i] (3^k*(9*w)-1)=9*B-1)
    (left : shortcutStep^[j] D=2^k*w-1)
    (right : shortcutStep^[j] (9*D-1)=2^k*(9*w)-1) :
    shortcutStep^[i+k+j] D=B ∧ shortcutStep^[i+k+j] (9*D-1)=9*B-1 := by
  constructor
  · rw [Function.iterate_add_apply,left,Function.iterate_add_apply,run _ _ wp,lo]
  · rw [Function.iterate_add_apply,right,Function.iterate_add_apply,run _ _ (by positivity),hi]

theorem budget {n1 n2 q1 q2 S T X Y B D G : ℕ} (q1p : 0<q1) (tp : 0<T) (gp : 0<G)
    (lo : q1*X≤n1*B) (hi : q2*D<n2*Y) (mid : T*Y≤S*X)
    (scale : G*(n1*n2)*S≤(q1*q2)*T) : G*D<B := by
  apply Nat.lt_of_mul_lt_mul_left (a:=q1*q2*T)
  calc
    _ = (q1*T*G)*(q2*D) := by ring
    _ < (q1*T*G)*(n2*Y) := Nat.mul_lt_mul_of_pos_left hi (by positivity)
    _ = (G*q1*n2)*(T*Y) := by ring
    _ ≤ (G*q1*n2)*(S*X) := Nat.mul_le_mul_left _ mid
    _ = (G*n2*S)*(q1*X) := by ring
    _ ≤ (G*n2*S)*(n1*B) := Nat.mul_le_mul_left _ lo
    _ = (G*(n1*n2)*S)*B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ scale

theorem scaled {N Q k0 g k : ℕ} (initial : N*2^k0≤Q*3^k0)
    (room : k0+2*g≤k) : 2^g*N*2^k≤Q*3^k := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le room
  have m : (8:ℕ)^g≤9^g := Nat.pow_le_pow_left (by decide) _
  have p : (2:ℕ)^j≤3^j := Nat.pow_le_pow_left (by decide) _
  calc
    _ = (N*2^k0)*8^g*2^j := by
      rw [pow_add,pow_add,pow_mul,show (8:ℕ)^g=2^g*4^g by rw [←mul_pow];norm_num];ring_nf
    _ ≤ (Q*3^k0)*9^g*3^j := Nat.mul_le_mul (Nat.mul_le_mul initial m) p
    _ = _ := by rw [pow_add,pow_add,pow_mul];ring_nf
#print axioms evaluate
#print axioms bridge
#print axioms budget
#print axioms scaled
end CollatzConjecture.WalletPoleAffineWord
