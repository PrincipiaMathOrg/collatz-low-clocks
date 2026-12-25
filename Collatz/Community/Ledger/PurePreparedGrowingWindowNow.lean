import Collatz.Community.Ledger.PurePreparedDensityGrowingNow

namespace CollatzConjecture.PurePreparedGrowingWindowNow
open PurePreparedDensityFiniteNow PreparedActualTailNow
open SymbolicCompactTrialNow (K p)
noncomputable section
set_option maxHeartbeats 3000000

def C0 : ℝ := 17*9186/64+2*(127+K)/p+285

private theorem C0_nonneg : 0 ≤ C0 := by norm_num [C0,K,p]

private theorem radius_bound (m u : ℕ) (hm : m ≤ 3*u) :
    Real.sqrt (18*(3/2:ℝ)^(m+3)) ≤ 8*(15/8:ℝ)^u := by
  have hpow : (3/2:ℝ)^(m+3) ≤ (3/2:ℝ)^(3*u+3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hstep : ((3/2:ℝ)^3)^u ≤ ((15/8:ℝ)^2)^u :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hr : 18*(3/2:ℝ)^(m+3) ≤ (8*(15/8:ℝ)^u)^2 := by
    calc
      _ ≤ 18*(3/2:ℝ)^(3*u+3) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = (243/4:ℝ)*((3/2:ℝ)^3)^u := by rw [pow_add,pow_mul]; ring
      _ ≤ 64*((15/8:ℝ)^2)^u := by
        calc
          _ ≤ (243/4:ℝ)*((15/8:ℝ)^2)^u := mul_le_mul_of_nonneg_left hstep (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by rw [←pow_mul,mul_pow,←pow_mul,show 2*u=u*2 by omega]; norm_num
  calc
    _ ≤ Real.sqrt ((8*(15/8:ℝ)^u)^2) := Real.sqrt_le_sqrt hr
    _ = _ := Real.sqrt_sq (by positivity)

/-- Uniform finite physical failure bound even as the initial dyadic
conditioning depth grows. No independence of the two actual arms. -/
theorem growing_window_bound (d m H u r N X : ℕ) (hd : 2 ≤ d)
    (hN : N%2=1) (hH : 0 < H) (hX : (2:ℕ)^(2*H) ≤ X)
    (hC : cutoff d ≤ 2^H) (hm : m ≤ 3*u) (hu : (4:ℕ)^u ≤ H) :
    ((missing d m H r N X).card:ℝ)/(X:ℝ) ≤
      19*(d:ℝ)/Real.sqrt (H:ℝ)+(38*(3*(u:ℝ)+3)+C0)/(2:ℝ)^u+
      (17/8:ℝ)*(15/16:ℝ)^u+5/(2:ℝ)^H := by
  have hr := radius_bound m u hm
  have hpow : (((2:ℝ)^u)^2) ≤ (H:ℝ) := by
    have h : (4:ℝ)^u ≤ (H:ℝ) := by exact_mod_cast hu
    rw [←pow_mul,show u*2=2*u by omega,pow_mul,show (2:ℝ)^2=4 by norm_num]
    exact h
  have hroot : (2:ℝ)^u ≤ Real.sqrt (H:ℝ) := by
    calc
      _ = Real.sqrt (((2:ℝ)^u)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hpow
  have hp : 0 < (2:ℝ)^u := by positivity
  have hs : 0 < Real.sqrt (H:ℝ) := hp.trans_le hroot
  have hmR : (m:ℝ) ≤ 3*(u:ℝ) := by exact_mod_cast hm
  have heq : jointBudget m d=19*(d:ℝ)+
      (38*((m:ℝ)+3)+C0)+(17/64:ℝ)*Real.sqrt (18*(3/2:ℝ)^(m+3)) := by
    unfold jointBudget budget C0
    push_cast
    ring
  have hlin : (38*((m:ℝ)+3)+C0)/Real.sqrt (H:ℝ) ≤
      (38*(3*(u:ℝ)+3)+C0)/(2:ℝ)^u := by
    calc
      _ ≤ (38*(3*(u:ℝ)+3)+C0)/Real.sqrt (H:ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hs.le
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith [C0_nonneg,show 0≤(u:ℝ) by positivity]) hp hroot
  have hrad : (17/64:ℝ)*Real.sqrt (18*(3/2:ℝ)^(m+3))/Real.sqrt (H:ℝ) ≤
      (17/8:ℝ)*(15/16:ℝ)^u := by
    calc
      _ ≤ ((17/8:ℝ)*(15/8:ℝ)^u)/Real.sqrt (H:ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hs.le
      _ ≤ ((17/8:ℝ)*(15/8:ℝ)^u)/(2:ℝ)^u :=
        div_le_div_of_nonneg_left (by positivity) hp hroot
      _ = _ := by rw [mul_div_assoc,←div_pow]; norm_num
  have h := finite_dyadic_block_bound d m H r N X hd hN hH hX hC
  rw [heq,add_div,add_div] at h
  linarith
#print axioms growing_window_bound
end
end CollatzConjecture.PurePreparedGrowingWindowNow
