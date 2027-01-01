import Collatz.Community.Ledger.HybridLowerTiltAbsorptionNow
import Collatz.Community.Ledger.SymbolicWarmTailNow

namespace CollatzConjecture.HybridLowerTiltWarmNow
open SymbolicAffineFairBits SymbolicAffinePotential
open SymbolicSurvivalDirectNow SymbolicWarmTailNow
open HybridLowerTiltAbsorptionNow
noncomputable section
set_option maxHeartbeats 5000000

private theorem gap_step (s : State) (b : Bool) : (next s b).1 ≤ s.1+1 := by
  rcases s with ⟨q,e⟩
  by_cases he : e%2=0
  · cases b <;> simp [next,he]
  · cases b
    · simp [next,he]
    · by_cases hq : q=0 <;> simp [next,he,hq] <;> omega

private theorem moment_nonneg (W : ℕ) (s : State) : 0 ≤ moment W s := by
  induction W generalizing s with
  | zero => exact V_nonneg _
  | succ W ih =>
    simp only [moment]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

private theorem at_absorb (n : ℕ) (s : State) (ha : absorb s) :
    surv absorb n s=0 := by cases n <;> simp [surv,ha]

/-- Uniform absorption below a fixed carry radius can be averaged over
a fair warm prefix using a single moment bound. The bad warm states
are charged by their nonnegative carry, and no conditional independence
of the two physical arms is asserted. -/
theorem warm_mass (J T W : ℕ) (s : State) (R c : ℝ)
    (hR : 0<R) (hc : 0≤c) (hc' : c≤1)
    (hgap : s.1+W≤J)
    (hgood : ∀ x : State, x.1≤J → V x≤R →
      c≤1-surv absorb T x) :
    c*(1-moment W s/R)≤1-surv absorb (W+T) s := by
  induction W generalizing s with
  | zero =>
    simp only [moment,Nat.zero_add]
    by_cases h : V s≤R
    · have hg := hgood s (by omega) h
      have hn := div_nonneg (V_nonneg s) hR.le
      calc
        _ ≤ c*1 := mul_le_mul_of_nonneg_left (by linarith) hc
        _ ≤ _ := by simpa using hg
    · have hd : 1≤V s/R := (le_div_iff₀ hR).2 (by linarith)
      have hm := mul_nonpos_of_nonneg_of_nonpos hc (show 1-V s/R≤0 by linarith)
      linarith [(surv_bounds absorb T s).2]
  | succ W ih =>
    by_cases ha : absorb s
    · rw [at_absorb (W+1+T) s ha,sub_zero]
      have hn := div_nonneg (moment_nonneg (W+1) s) hR.le
      exact (mul_le_mul_of_nonneg_left (show 1-moment (W+1) s/R≤1 by linarith) hc).trans
        (by simpa using hc')
    · have h0 := ih (next s false) (by have := gap_step s false;omega)
      have h1 := ih (next s true) (by have := gap_step s true;omega)
      rw [show W+1+T=(W+T)+1 by omega]
      simp only [moment,surv,ha,if_false]
      calc
        _ = (c*(1-moment W (next s false)/R)+
              c*(1-moment W (next s true)/R))/2 := by
            field_simp [hR.ne'] <;> ring
        _ ≤ ((1-surv absorb (W+T) (next s false))+
              (1-surv absorb (W+T) (next s true)))/2 :=
            div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
        _ = _ := by ring

/-- Rational finite lower bound at the published warm scale. The
first-zero carry cap 37336 is independent of both L and H; the
last 157 ticks suffice by the stronger zero-gap cleanup bound. -/
theorem warm_absorption (L J H B : ℕ) (s : State) (z : ℝ)
    (hq : s.1≤L+J) (hV : V s≤Real.sqrt (18*(3/2:ℝ)^L))
    (hz : 0<z) (hz' : z≤1/512) (hH : 0<H) (hB : 157≤B)
    (hgap : 16*((9*L+J:ℕ):ℝ)≤z*(H:ℝ)) (hsize : 256≤z^2*(H:ℝ)) :
    3/(64*(2:ℝ)^B*(1+z^2)^H)≤1-surv absorb (8*L+(H+B)) s := by
  let c : ℝ := 1/((2:ℝ)^B*16*(1+z^2)^H)
  have hc : 0≤c := by dsimp [c]; positivity
  have hc' : c≤1 := by
    dsimp [c]
    have h1 : 1≤(2:ℝ)^B := one_le_pow₀ (by norm_num)
    have h2 : 1≤(1+z^2:ℝ)^H := one_le_pow₀ (by nlinarith [sq_nonneg z])
    have hp : 0<(2:ℝ)^B*16*(1+z^2)^H := by positivity
    apply (div_le_iff₀ hp).2
    have hm := mul_le_mul h1 h2 (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(2:ℝ)^B)
    nlinarith only [hm]
  have hgood : ∀ x : State, x.1≤9*L+J → V x≤148 →
      c≤1-surv absorb (H+B) x := by
    intro x hx hv
    have hx' : (x.1:ℝ)≤((9*L+J:ℕ):ℝ) := by exact_mod_cast hx
    have hg : 16*(x.1:ℝ)≤z*(H:ℝ) := by linarith
    exact finite_absorption z 37336 31 B H x hz hz' (by norm_num) hH
      (by linarith) (by norm_num) (by omega) hg hsize
  have hm := warm_mass (9*L+J) (H+B) (8*L) s 148 c
    (by norm_num) hc hc' (by omega) hgood
  have hv := warm_radius L s hV
  calc
    _ = c*(3/4) := by
      dsimp [c]
      field_simp [show (2:ℝ)^B≠0 by positivity, show (1+z^2:ℝ)^H≠0 by positivity] <;> ring
    _ ≤ c*(1-moment (8*L) s/148) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    _ ≤ _ := hm

#print axioms warm_mass
#print axioms warm_absorption
end
end CollatzConjecture.HybridLowerTiltWarmNow
