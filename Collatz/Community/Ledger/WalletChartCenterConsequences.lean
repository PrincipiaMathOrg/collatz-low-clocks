import Collatz.Community.Ledger.WalletChartBothEscapes
namespace CollatzConjecture.WalletChartCenterConsequences
open WalletChartAccumulation (Center Fault)
open WalletChartFaultTables (Mem)
open WalletChartNaturalPrice (W)
open WalletCriticalSampleCheck (axis)
open WalletLadderWords (up)
local notation "T" => shortcutStep

theorem punctured_of {z r} (absent:¬Center z r):∃ e:ℕ,∀t:ℕ,¬Fault z (r+2^e*(t+1)):=by
  unfold Center at absent
  push Not at absent
  obtain ⟨e,M,clear⟩:=absent
  refine ⟨e+M,fun t=>?_⟩
  have one:1≤2^e:=Nat.one_le_two_pow
  have gain:M≤2^e*(2^M*(t+1)):=calc
    M≤2^M:=Nat.lt_two_pow_self.le
    _≤2^M*(t+1):=Nat.le_mul_of_pos_right _ (by omega)
    _≤_:=Nat.le_mul_of_pos_left _ (by omega)
  simpa only [pow_add,Nat.mul_assoc] using clear (2^M*(t+1)) (by omega)

theorem punctured {z r}
    (bounded:∀g d c,Mem z g d→2^g*c=W*axis z r+d→0<c→
      ¬(Summable (fun i:ℕ=>1/(T^[i] c:ℝ)) ∧ Summable (fun i:ℕ=>1/(T^[i] (up c):ℝ)))):
    ∃ e:ℕ,∀t:ℕ,¬Fault z (r+2^e*(t+1)):=by
  apply punctured_of
  intro hit
  obtain ⟨_,g,d,c,mem,base,pos,_,lo,hi⟩:=WalletChartBothEscapes.joint hit
  exact bounded g d c mem base pos ⟨lo,hi⟩

theorem simultaneous {x y f:ℕ→ℝ} (xp:∀i,0<x i) (yp:∀i,0<y i) (fp:∀i,0<f i)
    (lo:Summable (fun i=>1/x i)) (hi:Summable (fun i=>1/y i)) (div:¬Summable (fun i=>1/f i))
    {K:ℝ} (kp:0<K) (N:ℕ):∃i≥N,K*f i < min (x i) (y i):=by
  by_contra! bad
  apply div
  apply Summable.of_norm_bounded_eventually_nat ((lo.add hi).mul_left K)
  filter_upwards [Filter.eventually_ge_atTop N] with i ge
  change ‖1/f i‖≤K*(1/x i+1/y i)
  have fx:=fp i
  have xx:=xp i
  have yy:=yp i
  rw [Real.norm_of_nonneg (by positivity)]
  have bound:=bad i ge
  have rule (z:ℝ) (zp:0<z) (fit:z≤K*f i):1/f i≤K*(1/z):=by
    have eq: K*(1/z)=K/z:=by ring
    rw [eq]
    exact (div_le_div_iff₀ (fp i) zp).mpr (by linarith)
  by_cases left:x i≤y i
  · rw [min_eq_left left] at bound
    have h:=rule _ (xp i) bound
    nlinarith [mul_nonneg kp.le (by positivity:0≤1/y i)]
  · rw [min_eq_right (by linarith)] at bound
    have h:=rule _ (yp i) bound
    nlinarith [mul_nonneg kp.le (by positivity:0≤1/x i)]

#print axioms punctured
#print axioms simultaneous
end CollatzConjecture.WalletChartCenterConsequences
