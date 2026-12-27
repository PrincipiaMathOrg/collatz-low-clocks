import Collatz.Community.Ledger.SymbolicCompactTrialNow
import Collatz.Community.Ledger.SymbolicSurvivalDirectNow
namespace CollatzConjecture.SymbolicMergerTailNow
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicCompactTrialNow SymbolicSurvivalDirectNow
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
def C (s : State) : ℝ := 19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186)+(127+K)/p
theorem C_pos (s : State) : 0<C s := by
  have hK : 0 ≤ K := by unfold K; positivity
  have hp : 0<p := by unfold p; positivity
  have h1 : 0<(127+K)/p := div_pos (by linarith) hp
  unfold C
  linarith [V_nonneg s,show 0 ≤ (s.1:ℝ) by positivity]
theorem upper (s : State) (H : ℕ) (hH : 0<H) :
    surv absorb H s ≤ C s/Real.sqrt (H:ℝ) := by
  let R := Real.sqrt (H:ℝ)
  have hR : 0<R := Real.sqrt_pos.2 (by exact_mod_cast hH)
  have hsq : R*R=(H:ℝ) := by
    dsimp [R]
    nlinarith [Real.sq_sqrt (show 0 ≤ (H:ℝ) by positivity)]
  have h1 := surv_le_cap absorb H s
  have h2 := merger_cap_sqrt H s hH
  change (H:ℝ)*surv absorb H s ≤ MCap H s at h1
  have h3 : (H:ℝ)*surv absorb H s ≤ R*C s := h1.trans h2
  apply (le_div_iff₀ hR).2
  rw [←hsq] at h3
  apply le_of_mul_le_mul_left _ hR
  calc
    R*(surv absorb H s*R)=R*R*surv absorb H s := by ring
    _ ≤ R*C s := h3
private theorem lower_scale (q : ℕ) (h : 0<q) (H : ℕ) (hH : 0<H) :
    ((q:ℝ)/Real.sqrt ((q:ℝ)^2+4))/Real.sqrt (H:ℝ) ≤ L H (q:ℝ) := by
  have hR : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hx : (q:ℝ)^2+3*(H:ℝ)+1 ≤ ((q:ℝ)^2+4)*(H:ℝ) := by
    have hm := mul_nonneg (show 0 ≤ (q:ℝ)^2+1 by positivity) (show 0 ≤ (H:ℝ)-1 by linarith)
    nlinarith
  unfold L
  rw [div_div,←Real.sqrt_mul (show 0 ≤ (q:ℝ)^2+4 by positivity)]
  exact div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hx)
private theorem zero_scale (c : ℝ) (hc : 0 ≤ c) (H : ℕ) (hH : 0<H) :
    (c/Real.sqrt 5)/Real.sqrt (H:ℝ) ≤ c/Real.sqrt (3*(H:ℝ)+2) := by
  have hR : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  rw [div_div,←Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
  exact div_le_div_of_nonneg_left hc (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (by linarith))
theorem sharp_tail (s : State) (hs : s≠(0,0)) :
    ∃ c : ℝ, 0<c ∧ ∀ H : ℕ, 0<H →
      c/Real.sqrt (H:ℝ) ≤ surv absorb H s ∧ surv absorb H s ≤ C s/Real.sqrt (H:ℝ) := by
  rcases s with ⟨q,e⟩
  by_cases hq : q=0
  · subst q
    have he : e≠0 := by intro h; subst e; exact hs rfl
    obtain ⟨c,hc,hc1,hall⟩ := zero_gap_lower e he
    refine ⟨c/Real.sqrt 5,by positivity,?_⟩
    intro H hH
    exact ⟨(zero_scale c hc.le H hH).trans (hall H),upper (0,e) H hH⟩
  · have hq' : 0<q := by omega
    refine ⟨(q:ℝ)/Real.sqrt ((q:ℝ)^2+4),by positivity,?_⟩
    intro H hH
    exact ⟨(lower_scale q hq' H hH).trans (absorbed_lower_positive_gap H (q,e)),upper (q,e) H hH⟩
#print axioms upper
#print axioms sharp_tail
end
end CollatzConjecture.SymbolicMergerTailNow
