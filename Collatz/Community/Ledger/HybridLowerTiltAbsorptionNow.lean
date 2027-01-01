import Collatz.Community.Ledger.HybridLowerTiltClockNow
import Collatz.Community.Ledger.HybridLowerTiltLikelihoodNow
import Collatz.Community.Ledger.SymbolicFiniteWordMassNow
import Collatz.Community.Ledger.SymbolicMergerValuation

namespace CollatzConjecture.HybridLowerTiltAbsorptionNow
open SymbolicAffineFairBits SymbolicAffinePotential
open HybridLowerTiltPotentialNow HybridLowerTiltLikelihoodNow
open HybridLowerTiltClockNow SymbolicSurvivalDirectNow
open Classical
noncomputable section
set_option maxHeartbeats 6000000

def goodReward (R : ℝ) (s : State) : ℝ := if V s ≤ R then 1 else 0
def badReward (R : ℝ) (s : State) : ℝ := if R < V s then R else 0

theorem goodReward_bounds (R : ℝ) (s : State) :
    0 ≤ goodReward R s ∧ goodReward R s ≤ 1 := by
  unfold goodReward
  split <;> norm_num

theorem reward_partition (z R : ℝ) (hz : 0 < z)
    (H : ℕ) (s : State) :
    firstZeroPayoff z (badReward R) H s +
      R * firstZeroPayoff z (goodReward R) H s =
      R * (1 - noHit ((1-z)/(1+z)) H s) := by
  induction H generalizing s with
  | zero =>
    by_cases hq : s.1=0
    · simp only [firstZeroPayoff,noHit,hq,if_true,sub_zero,goodReward,badReward]
      by_cases hv : V s ≤ R
      · simp [hv,not_lt.mpr hv]
      · simp [hv,lt_of_not_ge hv]
    · simp [firstZeroPayoff,noHit,hq]
  | succ H ih =>
    by_cases hq : s.1=0
    · simp only [firstZeroPayoff,noHit,hq,if_true,sub_zero,goodReward,badReward]
      by_cases hv : V s ≤ R
      · simp [hv,not_lt.mpr hv]
      · simp [hv,lt_of_not_ge hv]
    · have h0 := ih (next s false)
      have h1 := ih (next s true)
      simp only [firstZeroPayoff,noHit,hq,if_false,bitUp]
      by_cases he : s.2%2=0
      · simp only [he,if_true]
        linear_combination (1/2:ℝ)*h0+(1/2:ℝ)*h1
      · simp only [he,if_false,ratio_up z hz]
        linear_combination ((1-z)/2)*h0+((1+z)/2)*h1

theorem good_quarter (z R : ℝ) (hz : 0<z) (hz' : z≤1/512)
    (hR : 0<R) (H : ℕ) (s : State) (hV : V s+9186≤R/4)
    (hh : noHit ((1-z)/(1+z)) H s≤1/3) :
    1/4 ≤ firstZeroPayoff z (goodReward R) H s := by
  have hb := firstZeroLarge_bound z R hz.le hz' hR H s
  change firstZeroPayoff z (badReward R) H s≤V s+9186 at hb
  have hp := reward_partition z R hz H s
  have hm := mul_le_mul_of_nonneg_left hh hR.le
  by_contra! h
  have hm' := mul_lt_mul_of_pos_left h hR
  nlinarith only [hb,hV,hp,hm,hm',hR]

/-- Convenient finite bias conditions, with no square root in the
statement. They hold for z=16(J+sqrt H)/H, for starting gap at most J. -/
theorem noHit_third (z : ℝ) (hz : 0<z) (hz' : z≤1)
    (H : ℕ) (hH : 0<H) (s : State)
    (hgap : 16*(s.1:ℝ)≤z*(H:ℝ)) (hsize : 256≤z^2*(H:ℝ)) :
    noHit ((1-z)/(1+z)) H s≤1/3 := by
  have hH' : 0<(H:ℝ) := by exact_mod_cast hH
  have ha : (s.1:ℝ)/z≤(H:ℝ)/16 := by
    apply (div_le_iff₀ hz).2
    nlinarith only [hgap]
  have hb : 1/(2*z^2)≤(H:ℝ)/512 := by
    apply (div_le_iff₀ (show 0<2*z^2 by positivity)).2
    nlinarith only [hsize]
  have hc := noHit_clock_z z hz hz' H s
  have hd : (H:ℝ)*noHit ((1-z)/(1+z)) H s≤(H:ℝ)/3 := by
    change (H:ℝ)*noHit ((1-z)/(1+z)) H s≤_ at hc
    linarith only [ha,hb,hc,hH']
  by_contra! hn
  have hm := mul_lt_mul_of_pos_left hn hH'
  linarith

/-- A zero-gap state of bounded square-root carry has a deterministic
short absorbing word, by the checked signed cleanup, not a
conjecture about convergence of positive integer orbits. -/
theorem zero_word (R : ℝ) (K : ℕ) (e : ℤ)
    (hV : V (0,e)≤R) (hbits : R^2<(2:ℝ)^K) :
    ∃ w : List Bool, w.length≤5*K+2 ∧ trace (0,e) w=(0,0) := by
  have hR : 0≤R := (V_nonneg (0,e)).trans hV
  have hsq : (V (0,e))^2=|(e:ℝ)| := by
    simp only [V,carry,Prod.fst,Prod.snd,pow_zero,div_one]
    exact Real.sq_sqrt (abs_nonneg _)
  have hcast : (e.natAbs:ℝ)=|(e:ℝ)| := by
    first
    | exact Int.cast_natAbs e
    | cases e with
      | ofNat n => simp
      | negSucc n => simp [Int.negSucc_eq]
  have habs : (e.natAbs:ℝ)<(2:ℝ)^K := by
    rw [hcast,←hsq]
    have hprod : 0 ≤ (R - V (0,e)) * (R + V (0,e)) :=
      mul_nonneg (sub_nonneg.mpr hV) (add_nonneg hR (V_nonneg (0,e)))
    have hsqle : (V (0,e))^2 ≤ R^2 := by nlinarith [hprod]
    exact hsqle.trans_lt hbits
  have he : e.natAbs<2^K := by exact_mod_cast habs
  obtain ⟨l,⟨r,hr⟩,hl⟩ := SymbolicMergerClocks.cleanup_bits e K he
  obtain ⟨w,hw,hfollow⟩ := word_exists (0,e) r l
  refine ⟨w,hw.le.trans hl,?_⟩
  apply trace_absorbs (0,e) r w hfollow
  · simpa [other,hw] using hr 0
  · simpa [other,hw] using hr 1

private theorem inverse_pow_le_one (B : ℕ) : 1/(2:ℝ)^B≤1 := by
  apply (div_le_iff₀ (show 0<(2:ℝ)^B by positivity)).2
  simpa using (one_le_pow₀ (show (1:ℝ)≤2 by norm_num) : 1≤(2:ℝ)^B)

private theorem surv_absorbed (B : ℕ) (s : State) (hs : absorb s) :
    surv absorb B s=0 := by
  cases B <;> simp [surv,hs]

/-- A single absorbing word of length at most B accounts for at least
one full length-B cylinder. No prefix-free counting choice is needed. -/
theorem absorption_of_word (s : State) (w : List Bool) (B : ℕ)
    (hw : w.length≤B) (ha : trace s w=(0,0)) :
    1/(2:ℝ)^B≤1-surv absorb B s := by
  induction w generalizing s B with
  | nil =>
    have h : absorb s := by simpa [trace,absorb] using ha
    rw [surv_absorbed B s h,sub_zero]
    exact inverse_pow_le_one B
  | cons b w ih =>
    cases B with
    | zero => simp at hw
    | succ B =>
      by_cases hs : absorb s
      · rw [surv_absorbed (B+1) s hs,sub_zero]
        exact inverse_pow_le_one (B+1)
      · have hw' : w.length≤B := by simpa using hw
        have ha' : trace (next s b) w=(0,0) := by simpa [trace] using ha
        have hi := ih (next s b) B hw' ha'
        have h0 := (surv_bounds absorb B (next s false)).2
        have h1 := (surv_bounds absorb B (next s true)).2
        simp only [surv,hs,if_false,pow_succ]
        rw [show 1/((2:ℝ)^B*2)=(1/(2:ℝ)^B)/2 by
          field_simp [show (2:ℝ)^B≠0 by positivity] <;> ring]
        cases b <;> linarith

/-- First-hit good mass converts into absorbed mass by a fixed
additional clock. This induction pays cleanup once at the first hit,
never once per possible stopping time. -/
theorem fair_cleanup (R : ℝ) (K B H : ℕ) (s : State)
    (hbits : R^2<(2:ℝ)^K) (hB : 5*K+2≤B) :
    (1/(2:ℝ)^B)*firstZeroPayoff 0 (goodReward R) H s≤
      1-surv absorb (H+B) s := by
  have hz : ∀ n (x : State), x.1=0 →
      (1/(2:ℝ)^B)*goodReward R x≤1-surv absorb (n+B) x := by
    intro n x hx
    by_cases hv : V x≤R
    · rcases x with ⟨q,e⟩
      change q=0 at hx
      subst q
      obtain ⟨w,hw,ha⟩ := zero_word R K e hv hbits
      -- Use the fixed cleanup clock, avoiding a loss from padding.
      have hp : w.length≤B := hw.trans hB
      -- padding preserves absorption, and at least 2^(-B) mass.
      have hmono : ∀ (j k : ℕ) (y : State),
          surv absorb (j+k) y ≤ surv absorb k y := by
        intro j k
        induction k with
        | zero =>
          intro y
          by_cases hy : absorb y
          · rw [surv_absorbed (j+0) y hy,surv_absorbed 0 y hy] <;> norm_num
          · simpa [surv,hy] using (surv_bounds absorb (j+0) y).2
        | succ k ih =>
          intro y
          by_cases hy : absorb y
          · rw [surv_absorbed (j+(k+1)) y hy,surv_absorbed (k+1) y hy] <;> norm_num
          · rw [show j+(k+1)=(j+k)+1 by omega]
            simp only [surv,hy,if_false]
            linarith [ih (next y false),ih (next y true)]
      have h := absorption_of_word (0,e) w B hp ha
      have hm := hmono n B (0,e)
      simp only [goodReward,hv,if_true,mul_one]
      linarith
    · simp only [goodReward,hv,if_false,mul_zero]
      linarith [(surv_bounds absorb (n+B) x).2]
  induction H generalizing s with
  | zero =>
    by_cases hq : s.1=0
    · simpa [firstZeroPayoff,hq] using hz 0 s hq
    · simp only [firstZeroPayoff,hq,if_false,mul_zero]
      linarith [(surv_bounds absorb (0+B) s).2]
  | succ H ih =>
    by_cases hq : s.1=0
    · simpa [firstZeroPayoff,hq] using hz (H+1) s hq
    · have hs : ¬absorb s := by
        intro h
        exact hq (congrArg Prod.fst (show s=(0,0) from h))
      have hfair : firstZeroPayoff 0 (goodReward R) (H+1) s =
          (firstZeroPayoff 0 (goodReward R) H (next s false)+
           firstZeroPayoff 0 (goodReward R) H (next s true))/2 := by
        simp only [firstZeroPayoff,hq,if_false]
        split <;> ring
      rw [hfair,show H+1+B=H+B+1 by omega]
      simp only [surv,hs,if_false]
      have h0 := ih (next s false)
      have h1 := ih (next s true)
      nlinarith only [h0,h1]

/-- Quantitative fair absorption: only the quadratic tilt penalty
depends on the length of the main clock. The cleanup constant depends
on the stopped carry bound, not on H. -/
theorem finite_absorption (z R : ℝ) (K B H : ℕ) (s : State)
    (hz : 0<z) (hz' : z≤1/512) (hR : 0<R) (hH : 0<H)
    (hV : V s+9186≤R/4) (hbits : R^2<(2:ℝ)^K) (hB : 5*K+2≤B)
    (hgap : 16*(s.1:ℝ)≤z*(H:ℝ)) (hsize : 256≤z^2*(H:ℝ)) :
    1/((2:ℝ)^B*16*(1+z^2)^H)≤1-surv absorb (H+B) s := by
  have hz1 : z≤1 := by linarith
  have hh := noHit_third z hz hz1 H hH s hgap hsize
  have hq := good_quarter z R hz hz' hR H s hV hh
  have hf := fair_payoff_lower z hz.le hz1 (goodReward R)
    (fun e => goodReward_bounds R (0,e)) H s hq
  have hc := fair_cleanup R K B H s hbits hB
  calc
    _ = (1/(2:ℝ)^B)*(1/(16*(1+z^2)^H)) := by
      field_simp [show (2:ℝ)^B≠0 by positivity,
        show (1+z^2:ℝ)^H≠0 by positivity] <;> ring
    _ ≤ (1/(2:ℝ)^B)*firstZeroPayoff 0 (goodReward R) H s :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ _ := hc

#print axioms reward_partition
#print axioms good_quarter
#print axioms noHit_third
#print axioms zero_word
#print axioms absorption_of_word
#print axioms fair_cleanup
#print axioms finite_absorption
end
end CollatzConjecture.HybridLowerTiltAbsorptionNow
