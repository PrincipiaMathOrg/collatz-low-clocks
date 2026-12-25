import Collatz.Community.Ledger.WalletFarClockGap
import Collatz.Community.Ledger.WalletChartExactEnvelope
import Collatz.Community.Ledger.WalletChartSurplus
namespace CollatzConjecture.WalletFarClockPhysical
open WalletChartNaturalPorts (slope owner)
open WalletChartNaturalPrice (W D)
open WalletChartExactEnvelope (top bottom)
open WalletCriticalSampleCheck (Row S axis)
open WalletPumpedContacts (clock)
open WalletPositiveFareFloor (Path)
open WalletLadderWords (C)
def v : Row→ℕ | .r29=>11 | .r40=>9 | .k24=>11
def bval : Row→Bool→ℕ
  | .r29,false=>14 | .r29,true=>8 | .r40,false=>13 | .r40,true=>14
  | .k24,false=>15 | .k24,true=>22
def num (z:Row) (b:Bool) (j g:ℕ):ℕ:=2^(j+g)*3^(bval z b)
def den (z:Row) (h:ℕ):ℕ:=2^(clock z+10)*3^(h+9)
def common (z:Row):ℕ:=2^20*3^(10+v z)
theorem norm_num' (z b j g):2^g*D*slope z b*2^j=num z b j g*common z:=by
  have e:D*slope z b=3^(bval z b)*common z:=by cases z <;> cases b <;> decide +kernel
  unfold num;rw [pow_add];linear_combination 2^g*2^j*e
theorem norm_den (z h):W*S z*3^19*3^h=den z h*common z:=by
  have e:W*S z*3^19=2^(clock z+10)*3^9*common z:=by cases z <;> decide +kernel
  unfold den;rw [pow_add 3 h 9];linear_combination 3^h*e
theorem far {z b j h g} (strict:num z b j g<den z h) (close:bottom*den z h<top*num z b j g):
    4598951774≤h ∧ 7289166140≤j+g:=by
  let N:=num z b j g
  let E:=den z h
  have n0:0<(N:ℝ):=by dsimp [N,num];positivity
  have e0:0<(E:ℝ):=by dsimp [E,den];positivity
  have s':(N:ℝ)<E:=by exact_mod_cast strict
  have c':(bottom:ℝ)*E<top*N:=by exact_mod_cast close
  let K:ℤ:=(h:ℤ)+9-bval z b
  let L:ℤ:=(j:ℤ)+g-clock z-10
  have bp:8≤bval z b ∧ bval z b≤22:=by cases z <;> cases b <;> decide
  have ip:24≤clock z:=by cases z <;> decide
  have id:Real.log (E:ℝ)-Real.log (N:ℝ)=K*Real.log 3-L*Real.log 2:=by
    dsimp [E,N,K,L,den,num];push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_add,Nat.cast_ofNat];ring
  have pos:0<K*Real.log 3-L*Real.log 2:=by rw [←id];exact sub_pos.mpr (Real.log_lt_log n0 s')
  have small:K*Real.log 3-L*Real.log 2<WalletFarClockGap.href:=by
    have h:=Real.log_lt_log (mul_pos (by norm_num [bottom]:0<(bottom:ℝ)) e0) c'
    rw [Real.log_mul (by norm_num [bottom]) (by positivity),Real.log_mul (by norm_num [top]) (by positivity)] at h
    rw [←id];unfold WalletFarClockGap.href;norm_num [top,bottom] at h;linarith
  have lo:=WalletFarClockGap.clocks (K:=K) (L:=L) (by dsimp [K];omega) pos small
  dsimp [K,L] at lo;omega
theorem h_le {j h x y} (p:Path j h x y):h≤j:=by induction p <;> omega
theorem affordable {z b R j h u g}
    (p:Path j h ((3199029554:ℤ)+3^19*(u:ℕ)) ((owner z b R:ℤ)+1))
    (strict:WalletChartSurplus.Strict z b false j h g)
    (short:j<4598951774 ∨ j+g<7289166140):2^g*C u<W*axis z R:=by
  have dene:=norm_den z h
  have nume:=norm_num' z b j g
  have a:num z b j g<den z h:=by
    change 2^g*D*slope z b*2^j<W*S z*3^19*3^h at strict
    rw [nume,dene] at strict
    exact Nat.lt_of_mul_lt_mul_right strict
  by_cases gap:top*num z b j g≤bottom*den z h
  · apply WalletChartExactEnvelope.pay p
    apply WalletChartExactEnvelope.from_slope
    rw [nume,dene,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ gap
  · have impossible:=far a (Nat.lt_of_not_ge gap)
    have bound:=h_le p
    omega
#print axioms far
#print axioms affordable
end CollatzConjecture.WalletFarClockPhysical
