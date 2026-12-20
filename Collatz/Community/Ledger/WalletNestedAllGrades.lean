import Collatz.Community.Ledger.WalletNestedFiniteGap
namespace CollatzConjecture.WalletNestedAllGrades
open WalletNestedExactSlope (Realized W E N a b)
open WalletCriticalSampleCheck (axis)
open WalletNestedSeed (Ball donor)

def TwoLogBound : Prop := ∀ k l:ℕ,0<k → 0<l → 3^k<2^l →
  -2000000000*(1+Real.log (max k l:ℕ))<Real.log (1-(3:ℝ)^k/2^l)

theorem scales {m B:ℕ} (big:10^12≤ m) (bp:0<B) (lim:B≤4*m):
    2000000000*(1+Real.log (B:ℝ)) < ((136:ℝ)+m)*Real.log 2 :=by
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0< m by omega)
  have bn:0<(B:ℝ):=by exact_mod_cast bp
  have mb:(1000000000000:ℝ)≤ m:=by exact_mod_cast big
  have cap:Real.log (B:ℝ)≤Real.log (4*(m:ℝ)):=Real.log_le_log bn (by exact_mod_cast lim)
  have id:4*(m:ℝ)=4000000000000*(m/1000000000000:ℝ):=by ring
  rw [id,Real.log_mul (by norm_num) (by positivity)] at cap
  have small:=Real.log_le_sub_one_of_pos (show (0:ℝ)< m/1000000000000 by positivity)
  have log2:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have low:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
  norm_num at log2 low
  have forty:=Real.log_le_log (by norm_num:0<(4000000000000:ℝ)) (show (4000000000000:ℝ)≤2^42 by norm_num)
  rw [Real.log_pow] at forty;norm_num at forty
  have endp:=mul_le_mul_of_nonneg_left low (show (0:ℝ)≤136+m by positivity)
  linarith only [mb,cap,small,log2,forty,endp]

theorem total (mat:TwoLogBound) {z g m R t} (ball:Ball z m R) (hit:Realized z m R t):
    2^g*donor t<W*axis z R ↔ N z g m≤E z m:=by
  by_cases short:m<10^12
  · exact WalletNestedFiniteGap.finite short ball hit
  refine ⟨fun paid=>?_,WalletNestedExactSlope.pays hit⟩
  by_contra! exp
  have tiny:=WalletNestedExactSlope.tiny ball hit paid exp
  let k:=m+b z
  let l:=g+m+a z
  have kp:0<k:=by cases z <;> simp [k,b] <;> omega
  have lp:0<l:=by cases z <;> simp [l,a] <;> omega
  change 3^k<2^l at exp
  change 2^(136+m)*(2^l-3^k)<2^l at tiny
  have nn:=Nat.sub_add_cancel exp.le
  have two:2≤(2:ℕ)^(136+m):=by simpa using Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 1≤136+m by omega)
  have tq:=Nat.mul_le_mul_right (2^l-3^k) two
  have narrow:(2:ℕ)^l<2*(3^k):=by omega
  have four:2*(3^k)≤(2:ℕ)^(2*k+1):=by rw [pow_succ,pow_mul];nlinarith only [Nat.pow_le_pow_left (by decide:3≤2^2) k]
  have level:l<2*k+1:=by
    by_contra! bad
    exact (narrow.trans_le four).not_ge (Nat.pow_le_pow_right (by decide) bad)
  have lim:max k l≤4*m:=by cases z <;> simp [k,b] at level ⊢ <;> omega
  have cost:=scales (m:=m) (by omega) (lt_of_lt_of_le kp (le_max_left _ _)) lim
  have lin:=mat k l kp lp exp
  have hi:(3:ℝ)^k<(2:ℝ)^l:=by exact_mod_cast exp
  have pot:(2:ℝ)^(136+m)*((2:ℝ)^l-3^k)<2^l:=by
    have s:(2:ℝ)^(136+m)*((2^l-3^k:ℕ):ℝ)<2^l:=by exact_mod_cast tiny
    simpa only [Nat.cast_sub exp.le,Nat.cast_pow,Nat.cast_ofNat] using s
  have free:1-(3:ℝ)^k/2^l < 1/(2:ℝ)^(136+m):=by
    field_simp
    linarith only [pot]
  have left:0<1-(3:ℝ)^k/2^l:=sub_pos.mpr ((div_lt_one (by positivity)).2 hi)
  have logs:=Real.log_lt_log left free
  rw [one_div,Real.log_inv,Real.log_pow] at logs
  push_cast at logs
  linarith only [lin,cost,logs]

#print axioms scales
#print axioms total
end CollatzConjecture.WalletNestedAllGrades
