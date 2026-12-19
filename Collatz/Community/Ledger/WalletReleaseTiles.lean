import Collatz.Community.Ledger.WalletReleaseCycles
namespace CollatzConjecture.WalletReleaseTiles
open WalletSignedNativeKernel (mu f)
open WalletReleaseCycles (Fits contact)
open WalletWholeCalledExit (B Y)
local notation "T" =>shortcutStep
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
structure Port where
 x : ℤ
 y : ℤ
 k : ℕ
 d : ℕ
 rem : ℕ
 p : ℕ
 q : ℕ
 deriving DecidableEq, Repr
def checked (a : Port) : Bool :=
  decide (f^[a.p] a.y=a.y ∧ mu a.p a.y=3^a.q ∧ a.y≥ -10 ∧ a.y<0 ∧
    1≤a.q ∧ a.q≤2 ∧ a.d≤19) && Fits a.x a.y a.k a.d a.rem

def book : List Port := [⟨-5,-1,9,5,7,1,1⟩,
⟨-7,-1,8,6,45,1,1⟩,
⟨-10,-1,9,9,445,1,1⟩,
⟨-17,-7,8,3,3,3,2⟩,
⟨-25,-5,7,4,3,3,2⟩,
⟨-37,-10,8,6,55,3,2⟩,
⟨-55,-10,7,6,29,3,2⟩,
⟨-82,-10,7,9,109,3,2⟩,
⟨-41,-7,7,5,3,3,2⟩,
⟨-61,-10,7,6,45,3,2⟩,
⟨-91,-10,7,6,9,3,2⟩,
⟨-136,-10,6,9,63,3,2⟩,
⟨-68,-10,7,7,7,3,2⟩,
⟨-34,-10,8,7,29,3,2⟩]

theorem book_true : book.all checked=true :=by decide +kernel

theorem receive {a : Port} (ok : checked a=true) {G I v z u J : ℕ} (smallZ : z≤496)
    (dyad : Y v+z=2^J*u) (realStep : (T^[J] (Y v):ℤ)=a.x+3^9*((3^G*u:ℕ):ℤ))
    (clocks : a.p*I+8≤J) (positive : 4≤a.p*I) (uPos : 0<u)
    (rem : (3^G*u)%2^a.d=a.rem) (e : G+a.k=a.q*I+(G+a.k)%a.q) :
    ∃ n,0<n ∧ n≤2*B v ∧ T^[a.d+J] (Y v)=T^[a.d+a.p*I] n :=by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨truth,fit⟩:=ok
  obtain ⟨ret,gain,lower,negative,qpos,qsmall,_⟩:=truth
  let b:=(G+a.k)%a.q
  have short:b≤1 :=by have h:=Nat.mod_lt (G+a.k) qpos;dsimp [b];omega
  have coeff:(3:ℕ)^b≤3 :=by interval_cases b <;> decide
  let C:=2^(a.p*I)*(3^b*u)
  have up:2^(a.p*I)*256≤(2:ℕ)^J :=by
    simpa [pow_add] using Nat.pow_le_pow_right (by decide : 0<2) clocks
  have wallet : Y v+z≤64*(2*B v) :=by unfold B Y;omega
  have co : 64*C≤Y v+z :=by
    have c1:=Nat.mul_le_mul_right u up
    have c2:=Nat.mul_le_mul_left (2^(a.p*I)*u) coeff
    rw [dyad]
    dsimp only [C]
    calc
      _ = 64*(2^(a.p*I)*u*3^b) :=by ring
      _ ≤ 64*(2^(a.p*I)*u*3) :=Nat.mul_le_mul_left _ c2
      _ ≤ 2^(a.p*I)*256*u :=by ring_nf;omega
      _ ≤ _ :=c1
  have lowerC : 16≤C :=by
    have hh : 16≤(2:ℕ)^(a.p*I) :=by exact Nat.pow_le_pow_right (by decide : 0<2) positive
    exact hh.trans (Nat.le_mul_of_pos_right _ (by positivity))
  let n:=(a.y+(C:ℤ)).toNat
  have cast : (n:ℤ)=a.y+C :=by dsimp [n];rw [Int.toNat_of_nonneg (by omega)]
  refine ⟨n,by omega,by omega,?_⟩
  apply contact (W:=3^G*u) (u:=((3^b*u:ℕ):ℤ)) realStep _ ret gain _ fit rem
  · rw [cast];dsimp [C] <;> push_cast <;> ring
  · push_cast
    have hpow: (3:ℤ)^(a.q*I)*(3:ℤ)^b=3^a.k*3^G :=by
      rw [←pow_add,←pow_add,←e,Nat.add_comm]
    linear_combination (u:ℤ)*hpow

#print axioms book_true
#print axioms receive
end CollatzConjecture.WalletReleaseTiles
