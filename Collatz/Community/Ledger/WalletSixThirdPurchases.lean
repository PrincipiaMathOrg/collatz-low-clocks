import Collatz.Community.Ledger.WalletSecondReceiver
import Collatz.Community.Ledger.WalletSecondReleasePurchase

namespace CollatzConjecture.WalletSixThirdPurchases
open WalletWholeCalledExit (Y B O)
open WalletMatchedCycles (follow)
open WalletMatchedReturn (periodic)
open WalletScaledSignedLift (physical)
local notation "T" => shortcutStep
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def book : List (ℕ×ℕ×ℕ) := [(68,200,1),(182,203,2),(196,200,0),(272,202,1),(368,204,2),(496,206,3)]
theorem data : ∀ c∈book, c.1≤496 ∧ 198≤c.2.1 ∧ c.2.2≤3 ∧
    follow 1 c.2.1 (-(c.1:ℤ))=(-17,125+c.2.2) :=by decide +kernel

def N (b h u : ℕ) :=2^(186+9*h)*3^(b+h)*u-7

theorem stock {z j b h u v : ℕ} (mem : (z,j,b)∈book) (pos : 0<u)
    (axis : Y v+z=2^(j+11*h)*u) : 0<N b h u ∧ N b h u≤2*B v :=by
  obtain ⟨small,big,cap,_⟩:=data _ mem
  change z≤496 at small; change 198≤j at big;change b≤3 at cap
  have base : 128*2^186*3^b≤2^j :=by
    calc
      _ ≤ 128*2^186*3^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) cap)
      _ ≤ 2^198 :=by decide +kernel
      _ ≤ 2^j :=Nat.pow_le_pow_right (by decide) big
  have exp : 2^(9*h)*3^h≤2^(11*h) :=by
    rw [pow_mul,pow_mul,←mul_pow];exact Nat.pow_le_pow_left (by decide) _
  have scaled := Nat.mul_le_mul (Nat.mul_le_mul base exp) (le_refl u)
  have size : 128*(2^(186+9*h)*3^(b+h)*u)≤Y v+z :=by
    rw [axis,pow_add 2 j,pow_add 2 186,pow_add 3 b]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using scaled
  have low : 8≤2^(186+9*h)*3^(b+h)*u :=by
    have enough:8≤2^(186+9*h) :=by exact Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤186+9*h by omega)
    exact (enough.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.le_mul_of_pos_right _ pos)
  unfold Y B N at *
  omega

theorem contact {z j b h u v k w : ℕ} (mem : (z,j,b)∈book) (pos : 0<u)
    (axis : Y v+z=2^(j+11*h)*u) (second : 3^(125+b+7*h)*u=15+2^(2+k)*w)
    (cell : (3^k*w)%4=3) :
    T^[2+(2+k+(j+11*h))] (Y v)=T^[2+(2+k+(186+9*h))] (N b h u) :=by
  have trace := (data _ mem).2.2.2
  change follow 1 j (-(z:ℤ))=(-17,125+b) at trace
  have yt:=periodic trace (by decide +kernel : follow 1 11 (-17)=(-17,7)) h
  have ya:(1:ℤ)*Y v= -(z:ℤ)+2^(j+11*h)*(u:ℤ):=by
    have a:(Y v:ℤ)+z=2^(j+11*h)*(u:ℤ):=by exact_mod_cast axis
    linarith only [a]
  have py:=physical (q:=1) (j:=j+11*h) (n:=Y v) (x:=-(z:ℤ)) (u:=(u:ℤ)) (by decide) ya
  norm_num only [Nat.cast_one] at py
  rw [yt] at py
  change (1:ℤ)*(T^[j+11*h] (Y v):ℤ)= -17+3^(125+b+7*h)*(u:ℤ) at py
  have sx:(3:ℤ)^(125+b+7*h)*(u:ℤ)=15+2^(2+k)*(w:ℤ):=by exact_mod_cast second
  have y0:(1:ℤ)*(T^[j+11*h] (Y v):ℤ)= -2+2^(2+k)*(w:ℤ):=by linarith only [py,sx]
  have yy := WalletSecondReceiver.common (h:=0) (wait:=1) (gain:=0) (K:=2+k)
    (w:=1+k) (by omega) (by omega) (by decide) y0 (by decide +kernel) (by decide +kernel) (by omega)
  have rt:=periodic (by decide +kernel : follow 1 186 (-7)=(-7,124)) (by decide +kernel : follow 1 9 (-7)=(-7,6)) h
  have np:0<N b h u:=(stock mem pos axis).1
  have eq:N b h u+7=2^(186+9*h)*3^(b+h)*u:=by unfold N at *;omega
  have con:(1:ℤ)*(N b h u)= -7+2^(186+9*h)*(3^(b+h)*(u:ℤ)):=by
    have a:(N b h u:ℤ)+7=2^(186+9*h)*3^(b+h)*(u:ℤ):=by exact_mod_cast eq
    linear_combination a
  have pn:=physical (q:=1) (j:=186+9*h) (n:=N b h u) (x:=-7) (u:=(3:ℤ)^(b+h)*u) (by decide) con
  norm_num only [Nat.cast_one] at pn
  rw [rt] at pn
  change (1:ℤ)*(T^[186+9*h] (N b h u):ℤ)= -7+3^(124+6*h)*(3^(b+h)*(u:ℤ)) at pn
  have exp:(3:ℤ)^(125+b+7*h)=3*(3^(124+6*h)*3^(b+h)):=by
    rw [←pow_add,show 125+b+7*h=(124+6*h+(b+h))+1 by omega,pow_succ,mul_comm]
  rw [exp] at sx
  have n0:(3:ℤ)*(T^[186+9*h] (N b h u):ℤ)= -6+2^(2+k)*(w:ℤ):=by linarith only [sx,pn]
  have nn := WalletSecondReceiver.common (h:=1) (wait:=1) (gain:=0) (K:=2+k)
    (w:=k) (by omega) (by omega) (by decide) n0 (by decide +kernel) (by decide +kernel) (by omega)
  apply WalletSecondReceiver.use (m:=1) (a:=3^k*w) (b:=3) (K:=2) _ _ (by decide +kernel) cell
  · push_cast;rw [yy,pow_add];ring
  · push_cast;exact nn

theorem funded {z j b h u v k w : ℕ} (mem : (z,j,b)∈book) (pos : 0<u)
    (below : ∀ n,0<n → n≤2*B v → ReachesOne n)
    (axis : Y v+z=2^(j+11*h)*u) (second : 3^(125+b+7*h)*u=15+2^(2+k)*w)
    (cell : (3^k*w)%4=3) : ReachesOne (O v) ∧ ReachesOne (9*O v-1) ∧ ReachesOne (9*B v-1) :=
  WalletSecondReleasePurchase.reaches_of_native below (stock mem pos axis).1 (stock mem pos axis).2
    (contact mem pos axis second cell)

#print axioms data
#print axioms stock
#print axioms funded
end CollatzConjecture.WalletSixThirdPurchases
