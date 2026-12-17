import Collatz.Community.Ledger.WalletNestedLogCertificate
import Collatz.Community.Ledger.WalletFarClockGap
import Collatz.Community.Ledger.WalletNestedExactSlope
namespace CollatzConjecture.WalletNestedFiniteGap
open WalletNestedExactSlope (N E a b Realized)
open WalletCriticalSampleCheck (axis Row)
open WalletNestedSeed (Ball donor)
local notation "A" => Real.log 3
local notation "B" => Real.log 2
local notation "Q" => (5750934602875680:ℕ)
local notation "P" => (9115015689657667:ℕ)
private theorem logarithm (x:ℝ) (xp:0<x):Real.log (x+1)-Real.log x≤1/x:=by
  have l:=Real.log_le_sub_one_of_pos (show 0<(x+1)/x by positivity)
  rw [Real.log_div (by positivity) xp.ne'] at l
  have norm:(x+1)/x-1=1/x:=by field_simp;ring
  rwa [norm] at l

private theorem determinant {k l:ℕ} (kp:0<k) (ks:k≤2000000000000):
    ((Q:ℤ)*l-(P:ℤ)*k)≠0:=by
  intro zero
  let r:ℤ:=483615324366283*l-766512153894657*k
  have eq:(k:ℤ)=5750934602875680*r:=by
    dsimp only [r]
    norm_num only [Nat.cast_ofNat] at zero
    linear_combination -483615324366283*zero
  by_cases rp : 0<r
  · have lo:1≤r:=Int.add_one_le_of_lt rp
    have fund:=mul_le_mul_of_nonneg_left lo (show (0:ℤ)≤5750934602875680 by decide)
    have ks':(k:ℤ)≤2000000000000:=by exact_mod_cast ks
    linarith only [eq,fund,ks']
  · have fund:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤5750934602875680 by decide) (le_of_not_gt rp)
    have kp':0<(k:ℤ):=by exact_mod_cast kp
    linarith only [eq,fund,kp']

theorem small_form {k l:ℕ} (kp:0<k) (ks:k≤2000000000000) (hi:3^k<2^l)
    (narrow:100000000000000000000*(2^l-3^k)<3^k):False:=by
  obtain ⟨c,d⟩:=WalletNestedLogCertificate.rational
  have cl:=WalletFarClockGap.log_above c (by decide) (by decide)
  have cr:=WalletFarClockGap.log_below d (by decide) (by decide)
  clear c d
  norm_num at cl cr
  let e:ℝ:=(Q:ℝ)*A-(P:ℝ)*B
  have en:e<0:=by dsimp [e];linarith only [cr]
  have el: -(1/10000000000000:ℝ)<e:=by
    have lg:=logarithm 99999999999999 (by norm_num)
    norm_num at lg
    dsimp [e];linarith only [cl,lg]
  let v:ℝ:=(l:ℝ)*B-(k:ℝ)*A
  have positive:0<v:=by
    have n:(3:ℝ)^k<2^l:=by exact_mod_cast hi
    have logs:=Real.log_lt_log (show 0<(3:ℝ)^k by positivity) n
    rw [Real.log_pow,Real.log_pow] at logs
    dsimp [v];linarith only [logs]
  have lower:(100000000000000000000:ℕ)*2^l<100000000000000000001*3^k:=by
    have eq:=Nat.sub_add_cancel hi.le
    nlinarith only [narrow,eq]
  have upper:=WalletFarClockGap.log_above (show WalletFarClockBox.Above k l 100000000000000000000 100000000000000000001 by unfold WalletFarClockBox.Above; exact lower) (by decide) (by decide)
  have vlow:v<1/100000000000000000000:=by
    have lg:=logarithm 100000000000000000000 (by norm_num)
    norm_num at lg upper
    dsimp [v];linarith only [lg,upper]
  let m:ℤ:=(Q:ℤ)*l-(P:ℤ)*k
  have mat:(m:ℝ)*B=(Q:ℝ)*v+k*e:=by unfold m v e;push_cast;ring
  have lowerB:(1/2:ℝ)≤B:=by have a:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num);norm_num at a;linarith
  have zero:m=0:=by
    have ku:(k:ℝ)≤2000000000000:=by exact_mod_cast ks
    have kz:(0:ℝ)≤k:=by positivity
    have l1:=mul_le_mul_of_nonneg_left el.le kz
    have l2:=mul_nonpos_of_nonneg_of_nonpos kz en.le
    norm_num at mat
    by_contra ne
    rcases lt_or_gt_of_ne ne with n|p
    · have mi:(m:ℝ)≤-1:=by exact_mod_cast (show m≤-1 by omega)
      have neg:=mul_le_mul_of_nonneg_right mi (show 0≤B by linarith)
      linarith only [mat,neg,lowerB,l1,ku,positive]
    · have mi:1≤(m:ℝ):=by exact_mod_cast (show 1≤ m by omega)
      have pos:=mul_le_mul_of_nonneg_right mi (show 0≤B by linarith)
      linarith only [mat,pos,lowerB,vlow,l2]
  exact determinant kp ks zero

theorem finite {z g m R t} (time:m<10^12) (ball:Ball z m R) (hit:Realized z m R t):
    2^g*donor t<WalletNestedExactSlope.W*axis z R ↔ N z g m≤E z m:=by
  refine ⟨fun paid=>?_,WalletNestedExactSlope.pays hit⟩
  by_contra! exp
  have tiny:=WalletNestedExactSlope.tiny ball hit paid exp
  have width:2*100000000000000000000≤(2:ℕ)^(136+m):=by
    have p:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 136≤136+m by omega)
    omega
  have big:=Nat.mul_le_mul_right (N z g m-E z m) width
  have add:=Nat.sub_add_cancel exp.le
  apply small_form (k:=m+b z) (l:=g+m+a z) (by cases z <;> simp [b] <;> omega) (by cases z <;> simp [b] <;> omega) exp
  change 100000000000000000000*(N z g m-E z m)<E z m
  omega

#print axioms small_form
#print axioms finite
end CollatzConjecture.WalletNestedFiniteGap
