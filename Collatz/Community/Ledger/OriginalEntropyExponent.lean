import Collatz.Community.Ledger.OriginalEntropyFamily
namespace CollatzConjecture.OriginalEntropyExponent
open OriginalPhysicalComponents (bad)
open OriginalEntropyFamily (rate dim)
noncomputable def p : ℝ:=Real.log 2/Real.log 3
noncomputable def odds : ℝ:=p/(1-p)
noncomputable def tilt : ℝ:=Real.log odds/Real.log 3
noncomputable def entropy (x : ℝ):= -(x*Real.log x+(1-x)*Real.log (1-x))/Real.log 2

theorem bounds : 1/2≤p ∧ p≤3/4 :=by
  have ln3 : 0<Real.log 3:=Real.log_pos (by norm_num)
  have lo : Real.log (3:ℝ)≤Real.log ((2:ℝ)^2) :=Real.log_le_log (by norm_num) (by norm_num)
  have hi : Real.log ((2:ℝ)^4)≤Real.log ((3:ℝ)^3) :=Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at lo
  rw [Real.log_pow,Real.log_pow] at hi
  unfold p
  exact ⟨(le_div_iff₀ ln3).mpr (by norm_num at lo;linarith),(div_le_iff₀ ln3).mpr (by norm_num at hi;linarith)⟩

theorem allowed : 0≤tilt ∧ tilt≤1 :=by
  obtain ⟨l,h⟩:=bounds
  have pos : 0<1-p :=by linarith
  have od : 1≤odds :=(le_div_iff₀ pos).mpr (by linarith)
  have high : odds≤3 :=(div_le_iff₀ pos).mpr (by linarith)
  have ln3 : 0<Real.log 3:=Real.log_pos (by norm_num)
  exact ⟨div_nonneg (Real.log_nonneg od) ln3.le,(div_le_iff₀ ln3).mpr (by simpa using Real.log_le_log (by linarith) high)⟩

theorem sharp : dim tilt=entropy p :=by
  obtain ⟨l,h⟩:=bounds
  have pos : 0<p :=by linarith
  have rem : 0<1-p :=by linarith
  have od : 0<odds:=div_pos pos rem
  have ln3 : 0<Real.log 3:=Real.log_pos (by norm_num)
  have cube : (3:ℝ)^tilt=odds :=by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold tilt
    rw [show Real.log 3*(Real.log odds/Real.log 3)=Real.log odds by field_simp [ln3.ne'],Real.exp_log od]
  have one : 1+odds=1/(1-p) :=by unfold odds;field_simp;ring
  have slope : tilt*Real.log 2=p*Real.log odds :=by unfold tilt p;ring
  have logarithm : Real.log (rate tilt)= -(p*Real.log p+(1-p)*Real.log (1-p)) :=by
    unfold rate
    rw [cube,one,Real.log_div (by positivity : (1:ℝ)/(1-p)≠0) (by positivity),
      Real.log_div (by norm_num) rem.ne',Real.log_one,Real.log_rpow (by norm_num),slope]
    unfold odds;rw [Real.log_div pos.ne' rem.ne'];ring
  unfold dim entropy;rw [logarithm]

/-- Optimized binary-entropy exponent for all genuine nonreaching component minima. -/
theorem all_sizes {N : ℕ} (pos : 0<N) :
    ((bad N).card:ℝ)≤4*(2*(N:ℝ))^(entropy p) :=by
  rw [←sharp];exact OriginalEntropyFamily.all_sizes allowed.1 allowed.2 pos
#print axioms sharp
#print axioms all_sizes
end CollatzConjecture.OriginalEntropyExponent
