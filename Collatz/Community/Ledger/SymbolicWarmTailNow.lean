import Collatz.Community.Ledger.SymbolicMergerTailNow

namespace CollatzConjecture.SymbolicWarmTailNow
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicSurvivalDirectNow
open SymbolicCompactTrialNow Classical
open private q_step from Collatz.Community.Ledger.SymbolicCompactTrialNow
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def warmCost (W : ℕ) (s : State) : ℝ :=
  19*((s.1:ℝ)+(W:ℝ))+(17/128:ℝ)*(moment W s+9186)+(127+K)/p

private theorem moment_nonneg (W : ℕ) (s : State) : 0 ≤ moment W s := by
  induction W generalizing s with
  | zero => exact V_nonneg s
  | succ W ih =>
    simp only [moment]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

private theorem warmCost_nonneg (W : ℕ) (s : State) : 0≤warmCost W s := by
  have hm := moment_nonneg W s
  have hp : 0<p := by unfold p; positivity
  have hk : 0≤K := by unfold K; positivity
  unfold warmCost
  exact add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (mul_nonneg (by norm_num) (add_nonneg hm (by norm_num))))
    (div_nonneg (add_nonneg (by norm_num) hk) hp.le)

private theorem warmCost_step (W : ℕ) (s : State) :
    (warmCost W (next s false)+warmCost W (next s true))/2 ≤ warmCost (W+1) s := by
  have h0 : ((next s false).1:ℝ)≤(s.1:ℝ)+1 := by exact_mod_cast q_step s false
  have h1 : ((next s true).1:ℝ)≤(s.1:ℝ)+1 := by exact_mod_cast q_step s true
  simp only [warmCost,moment,Nat.cast_succ]
  linarith

/-- Ignore the warm prefix for absorption, but average its normalized carry.
The slope gap changes by at most one in a physical tick. -/
theorem upper_after_warm (W H : ℕ) (s : State) (hH : 0<H) :
    surv absorb (W+H) s ≤ warmCost W s/Real.sqrt (H:ℝ) := by
  induction W generalizing s with
  | zero =>
    simpa [warmCost,moment,SymbolicMergerTailNow.C] using SymbolicMergerTailNow.upper s H hH
  | succ W ih =>
    rw [show W+1+H=(W+H)+1 by omega]
    by_cases ha : absorb s
    · simp only [surv,ha,ite_true]
      exact div_nonneg (warmCost_nonneg _ _) (Real.sqrt_nonneg _)
    · simp only [surv,ha,ite_false]
      calc
        _ ≤ (warmCost W (next s false)/Real.sqrt (H:ℝ)+
            warmCost W (next s true)/Real.sqrt (H:ℝ))/2 :=
          div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)
        _ = ((warmCost W (next s false)+warmCost W (next s true))/2)/Real.sqrt (H:ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (warmCost_step W s) (Real.sqrt_nonneg _)

/-- The exponential carry radius after the deterministic prefix is reduced
to a uniform expected radius by only eight times that prefix length. -/
theorem warm_radius (L : ℕ) (s : State)
    (hv : V s≤Real.sqrt (18*(3/2:ℝ)^L)) :
    moment (8*L) s≤37 := by
  have hr : 0≤rho^(8*L) := by unfold rho; positivity
  have hs : 0≤Real.sqrt (18*(3/2:ℝ)^L) := Real.sqrt_nonneg _
  have hsq : (rho^(8*L)*Real.sqrt (18*(3/2:ℝ)^L))^2≤25 := by
    have hcon : (rho^16*(3/2:ℝ))^L≤1 :=
      pow_le_one₀ (by norm_num [rho]) (by norm_num [rho])
    rw [mul_pow] at hcon
    rw [mul_pow,Real.sq_sqrt (by positivity),←pow_mul,show 8*L*2=16*L by omega,pow_mul]
    nlinarith only [hcon]
  have hsmall : rho^(8*L)*Real.sqrt (18*(3/2:ℝ)^L)≤5 := by
    by_contra! hgt
    have hpos := mul_pos (sub_pos.mpr hgt)
      (show 0<rho^(8*L)*Real.sqrt (18*(3/2:ℝ)^L)+5 by linarith [mul_nonneg hr hs])
    nlinarith only [hsq,hpos]
  have hm := moment_bound (8*L) s
  have hp := (mul_le_mul_of_nonneg_left hv hr).trans hsmall
  linarith

theorem upper_prepared_warm (L H J : ℕ) (s : State)
    (hq : s.1≤L+J) (hv : V s≤Real.sqrt (18*(3/2:ℝ)^L)) (hH : 0<H) :
    surv absorb (8*L+H) s ≤
      (19*((9*L+J:ℕ):ℝ)+(17/128:ℝ)*(37+9186)+(127+K)/p)/Real.sqrt (H:ℝ) := by
  apply (upper_after_warm (8*L) H s hH).trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hqR : (s.1:ℝ)≤(L:ℝ)+(J:ℝ) := by exact_mod_cast hq
  have hm := warm_radius L s hv
  unfold warmCost
  push_cast
  linarith

#print axioms upper_after_warm
#print axioms warm_radius
#print axioms upper_prepared_warm
end
end CollatzConjecture.SymbolicWarmTailNow
