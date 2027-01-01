import Collatz.Community.Ledger.WalletTertiaryShortest
namespace CollatzConjecture.WalletSevenClockPrice
open WalletWholeCalledExit (B Y)
open WalletInverseSquare (oddMoves)
local notation "T" =>shortcutStep
set_option exponentiation.threshold 1500
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def scale : ℕ :=2^789
def offset : ℕ :=2^565+5*3^365*2^199
def c0 : ℕ:=3^495*(2416530168341+112)-offset
def c1 : ℕ:=3^521
theorem balance {v u w t : ℕ} (axis : Y v+112=2^199*(3*u)) (second : 3^130*(3*u)=5+2^366*w)
    (third : 3^365*w=1+2^224*t) : scale*t=c0+c1*v :=by
  have good:3^495*(2416530168341+112)=c0+offset:=by decide +kernel
  have ad:scale*t+offset=3^495*(Y v+112):=by
    calc
      _=2^565*(1+2^224*t)+5*3^365*2^199 :=by unfold scale offset;ring
      _=2^199*3^365*(5+2^366*w) :=by rw [←third];ring
      _=3^495*(2^199*(3*u)) :=by rw [←second];ring
      _=_ :=by rw [axis]
  apply Nat.add_right_cancel (m:=offset)
  rw [ad,show 3^495*(Y v+112)=3^495*(2416530168341+112)+c1*v by unfold Y c1;ring,good];ac_rfl

theorem prices {v t : ℕ} (bal : scale*t=c0+c1*v) :
    3*(2*B v)+1<2*t ∧ 128*t≤243*(2*B v) :=by
  have pos:0<scale:=by decide +kernel
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=scale)
    rw [show scale*(2*t)=2*(scale*t) by ring,bal]
    have x:scale*(6*31006714834+1)<2*c0 :=by decide +kernel
    have y:scale*(6*32614907904)≤2*c1 :=by decide +kernel
    have sum:=Nat.add_lt_add_of_lt_of_le x (Nat.mul_le_mul_right v y)
    generalize scale=S at sum ⊢
    generalize c0=A at sum ⊢
    generalize c1=C at sum ⊢
    unfold B
    convert sum using 1 <;> ring
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [show scale*(128*t)=128*(scale*t) by ring,bal]
    have x:128*c0≤ scale*(486*31006714834):=by decide +kernel
    have y:128*c1≤ scale*(486*32614907904):=by decide +kernel
    have sum:=Nat.add_le_add x (Nat.mul_le_mul_right v y)
    generalize scale=S at sum ⊢
    generalize c0=A at sum ⊢
    generalize c1=C at sum ⊢
    unfold B
    convert sum using 1 <;> ring

theorem actual {v u w t : ℕ} (axis : Y v+112=2^199*(3*u)) (second : 3^130*(3*u)=5+2^366*w)
    (third : 3^365*w=1+2^224*t) :
    (∃ n,0<n ∧ n≤2*B v ∧ T^[7] n=t) ∧
    (∀ n≤2*B v,∀ h,T^[h] n=t → 7≤h ∧ 5≤oddMoves n h) :=by
  have price:=prices (balance axis second third)
  have big:224≤t:=by
    have q:=price.1
    clear axis second third price
    unfold B at q;omega
  exact WalletTertiaryShortest.witnesses (WalletTertiaryMixed.address third) price.1 price.2 big

#print axioms balance
#print axioms actual
end CollatzConjecture.WalletSevenClockPrice
