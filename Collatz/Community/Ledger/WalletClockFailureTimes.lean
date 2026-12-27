import Collatz.Community.Ledger.WalletClockSeparation
import Collatz.Community.Ledger.WalletChartHeightGap
namespace CollatzConjecture.WalletClockFailureTimes
open WalletChartExactEnvelope (top bottom)
open WalletChartNaturalPrice (W D Match)
open WalletChartNaturalPorts (slope owner)
open WalletFarClockPhysical (den num common bval norm_den norm_num')
open WalletPumpedContacts (clock)
open WalletCriticalSampleCheck (Row S axis)
open WalletChartAllMembers (Funded)
open WalletLadderWords (C)

structure Failure where
  z:Row
  b:Bool
  R:ℕ
  j:ℕ
  h:ℕ
  k:ℕ
  u:ℕ
  g:ℕ
  matched:Match z b R j h k (u:ℕ)
  funded:Funded z b j h k g
  debt:W*axis z R≤2^g*C u

def L (f:Failure):ℤ := (f.j:ℤ)+f.g-clock f.z-10
def K (f:Failure):ℤ := (f.h:ℤ)+9-bval f.z f.b
noncomputable def err (f:Failure):ℝ := K f*Real.log 3-L f*Real.log 2

theorem bounds (f:Failure):
    0<err f ∧ err f<WalletFarClockGap.href ∧ (f.R:ℝ)*err f<2:=by
  rcases f with ⟨z,b,R,j,h,k,u,g,p,fit,debt⟩
  let N:=num z b j g
  let E:=den z h
  have n0:0<(N:ℝ):=by dsimp [N,num];positivity
  have e0:0<(E:ℝ):=by dsimp [E,den];positivity
  have raw:=fit.1
  change 2^g*D*slope z b*2^j<W*S z*3^19*3^h at raw
  rw [norm_num',norm_den] at raw
  have strict:N<E:=Nat.lt_of_mul_lt_mul_right raw
  have close:bottom*E<top*N:=by
    by_contra! gap
    apply debt.not_gt
    apply WalletChartExactEnvelope.pay p.1
    apply WalletChartExactEnvelope.from_slope
    rw [norm_num',norm_den,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ gap
  have strict':(N:ℝ)<E:=by exact_mod_cast strict
  have c':(bottom:ℝ)*E<top*N:=by exact_mod_cast close
  let e:=Real.log (E:ℝ)-Real.log (N:ℝ)
  have id:err ⟨z,b,R,j,h,k,u,g,p,fit,debt⟩=e:=by
    dsimp [err,K,L,e,E,N,num,den];push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_add,Nat.cast_ofNat];ring
  rw [id]
  refine ⟨sub_pos.mpr (Real.log_lt_log n0 strict'),?_,?_⟩
  · have l:=Real.log_lt_log (mul_pos (by norm_num [bottom]:0<(bottom:ℝ)) e0) c'
    rw [Real.log_mul (by norm_num [bottom]) (by positivity),Real.log_mul (by norm_num [top]) (by positivity)] at l
    dsimp [e,WalletFarClockGap.href];norm_num [top,bottom] at l;linarith
  · have cmp:=WalletChartHeightGap.near p fit debt
    change R*(E-N)<2*N at cmp
    have gap:(R:ℝ)*((E:ℝ)-N)<2*N:=by exact_mod_cast (by simpa [Nat.cast_sub strict.le] using (show (R:ℝ)*((E-N:ℕ):ℝ)<2*(N:ℝ) by exact_mod_cast cmp) : (R:ℝ)*((E:ℝ)-N)<2*N)
    have l:=Real.log_le_sub_one_of_pos (div_pos e0 n0)
    rw [Real.log_div e0.ne' n0.ne'] at l
    have aa: (R:ℝ)*e≤R*((E:ℝ)/N-1):=mul_le_mul_of_nonneg_left l (by positivity)
    change (R:ℝ)*e<2
    apply aa.trans_lt
    field_simp;linarith

theorem separation (f₁ f₂:Failure) (lt:L f₁<L f₂):630138897≤L f₂-L f₁:=by
  have a:=bounds f₁
  have b:=bounds f₂
  apply WalletClockSeparation.separated (k:=K f₂-K f₁) (by omega:L f₂-L f₁>0)
  · push_cast;unfold err at a b;linarith [a.1,a.2.1,b.1,b.2.1]
  · push_cast;unfold err at a b;linarith [a.1,a.2.1,b.1,b.2.1]

#print axioms bounds
#print axioms separation
end CollatzConjecture.WalletClockFailureTimes
