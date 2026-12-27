import Collatz.Community.Ledger.PreparedActualTailNow
import Collatz.Community.Ledger.PreparedPureUpperSharpNow
import Collatz.Community.Ledger.PurePreparedDensityFiniteNow

namespace CollatzConjecture.PreparedSeparatedGapNow
open Function
open PreparedActualTailNow SymbolicAffineFairBits SymbolicFiniteFailureNow SymbolicSurvivalDirectNow
open private prefix_bounded from Collatz.Community.Ledger.PreparedAffineLinear
open private delta_injective from Collatz.Community.Ledger.PreparedPureUpperSharpNow
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def tilt (r : ℝ) : ℝ := (r+r⁻¹)/2

private theorem tilt_ge_one (r : ℝ) (hr : 0<r) : 1 ≤ tilt r := by
  have h : 0 ≤ (r-1)^2/r := div_nonneg (sq_nonneg _) hr.le
  have he : (r-1)^2/r=r+r⁻¹-2 := by field_simp [hr.ne'] <;> ring
  rw [he] at h
  unfold tilt
  linarith

/-- First-zero hit mass on the physical bit clock. Stays do not
consume any extra factor beyond the biased simple-walk bound. -/
theorem first_zero_hit_tilt (r : ℝ) (hr : 0<r) (H : ℕ) (s : State) :
    1-surv firstZero H s ≤ r^s.1*tilt r^H := by
  have hm := tilt_ge_one r hr
  have hmp : 0 ≤ tilt r := by linarith
  induction H generalizing s with
  | zero =>
    by_cases hs : firstZero s
    · have hq : s.1=0 := hs
      simp [surv,hs,hq]
    · simp [surv,hs] <;> positivity
  | succ H ih =>
    rcases s with ⟨q,e⟩
    by_cases hq : q=0
    · have hp : 1 ≤ tilt r^(H+1) := one_le_pow₀ hm
      simpa [surv,firstZero,hq] using hp
    · have hn : ¬firstZero (q,e) := hq
      have h0 := ih (next (q,e) false)
      have h1 := ih (next (q,e) true)
      simp only [surv,hn,if_false]
      by_cases he : e%2=0
      · have ha : (next (q,e) false).1=q := by simp [next,he]
        have hb : (next (q,e) true).1=q := by simp [next,he]
        rw [ha] at h0
        rw [hb] at h1
        have hle : r^q*tilt r^H ≤ r^q*tilt r^(H+1) := by
          rw [pow_succ]
          have h := mul_nonneg (mul_nonneg (pow_nonneg hr.le q) (pow_nonneg hmp H)) (sub_nonneg.mpr hm)
          nlinarith only [h]
        exact (show 1-(surv firstZero H (next (q,e) false)+surv firstZero H (next (q,e) true))/2
          ≤ r^q*tilt r^H by linarith).trans hle
      · have ha : (next (q,e) false).1=q+1 := by simp [next,he]
        have hb : (next (q,e) true).1=q-1 := by simp [next,he,hq]
        rw [ha] at h0
        rw [hb] at h1
        have hd : r^(q-1)=r^q*r⁻¹ := by
          calc
            _ = r^(q-1)*(r*r⁻¹) := by rw [mul_inv_cancel₀ hr.ne',mul_one]
            _ = _ := by rw [←mul_assoc,←pow_succ,show q-1+1=q by omega]
        calc
          _ ≤ (r^(q+1)*tilt r^H+r^(q-1)*tilt r^H)/2 := by linarith
          _ = _ := by rw [pow_succ r q,hd,pow_succ (tilt r) H];unfold tilt;ring

theorem hit_tilt_gap (r : ℝ) (hr : 0<r) (hr1 : r≤1) (H D : ℕ) (s : State) (hD : D ≤ s.1) :
    1-surv absorb H s ≤ r^D*tilt r^H := by
  have hmon : surv firstZero H s ≤ surv absorb H s :=
    surv_antitone_stop absorb firstZero (by intro t ht;change t=(0,0) at ht;simp [firstZero,ht]) H s
  have hpow : r^s.1 ≤ r^D := by
    rw [show s.1=D+(s.1-D) by omega,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hr.le _) (pow_le_one₀ hr.le hr1)
  have htilt : 0 ≤ tilt r^H := pow_nonneg (by linarith [tilt_ge_one r hr]) _
  linarith [first_zero_hit_tilt r hr H s,mul_le_mul_of_nonneg_right hpow htilt]

/-- Exact finite lower survival and upper hit bounds for actual
prepared families whose leading ternary exponents differ by more
than their conditioned prefix length. No independence premise. -/
theorem prepared_gap_tail (A z b c D E m v N : ℕ)
    (hA : A=1+8*z) (hz : z%2=1) (hD : D≤3^b) (hE : E≤3^c)
    (hd : D≤17) (he : E≤17) (hgap : b+m+3≤c) (hN : N%2=1) :
    ∃ q : ℕ, c-b-(m+3)≤q ∧ q≤c-b+(m+3) ∧
      ∀ H X : ℕ, 0<X →
        let frac := ((physicalFailures
          (fun i => 3^b*A^(2^m*(v+N*i))-D)
          (fun i => 3^c*A^(2^m*(v+N*i))-E) (m+3+H) X).card:ℝ)/(X:ℝ)
        L H (q:ℝ) ≤ frac+2*(2:ℝ)^H/(X:ℝ) ∧
        ∀ r : ℝ, 0<r → r≤1 →
          1 ≤ frac+2*(2:ℝ)^H/(X:ℝ)+r^(c-b-(m+3))*tilt r^H := by
  obtain ⟨p,C,hp1,hp2,_,_,hf⟩ := prefix_bounded A z b D m hA hz hD hd
  obtain ⟨q,F,hq1,hq2,_,_,hg⟩ := prefix_bounded A z c E m hA hz hE he
  let f := fun i : ℕ => shortcutStep^[m+3] (3^b*A^(2^m*i)-D)
  let g := fun i : ℕ => shortcutStep^[m+3] (3^c*A^(2^m*i)-E)
  let k := q-p
  let e : ℤ := (g 0:ℤ)-3^k*(f 0:ℤ)
  have hpow : (3:ℤ)^q=3^p*3^k := by rw [←pow_add,show p+k=q by dsimp [k];omega]
  have hconstant : (2:ℤ)^(m+3)*e=F-3^k*C := by
    have h0 := hf 0
    have h1 := hg 0
    rw [hpow] at h1
    change (2:ℤ)^(m+3)*(f 0:ℤ)=3^p*(A:ℤ)^(2^m*0)+C at h0
    change (2:ℤ)^(m+3)*(g 0:ℤ)=3^p*3^k*(A:ℤ)^(2^m*0)+F at h1
    dsimp only [e]
    linear_combination h1-3^k*h0
  have hrel : ∀ i : ℕ, (g i:ℤ)=3^k*(f i:ℤ)+e := by
    intro i
    have h0 := hf i
    have h1 := hg i
    rw [hpow] at h1
    have hh : (2:ℤ)^(m+3)*(g i:ℤ)=(2:ℤ)^(m+3)*(3^k*(f i:ℤ)+e) := by
      dsimp only [f,g]
      linear_combination h1-3^k*h0-hconstant
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(m+3)≠0) hh
  let s : State := (k,e)
  let Q : ℕ → ℤ := fun i => f (v+N*i)
  have ho : (3:ℕ)^p%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hcast : ∀ i : ℕ, (2:ℤ)^(m+3)*(f i:ℤ)=((3:ℕ)^p:ℤ)*(A:ℤ)^(2^m*i)+C := by
    intro i
    push_cast
    exact hf i
  have hδ : Delta Q :=
    odd_stride (fun i => (f i:ℤ)) (PreparedQuotientPhase.quotient_delta A z (3^p) m C
      (fun i => (f i:ℤ)) hA hz ho hcast) v N hN
  have hstep : ∀ n : ℕ, SymbolicAffineMerger.step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := SymbolicAffineMerger.step) (fun _ => rfl)
  have hk : c-b-(m+3)≤k := by dsimp [k];omega
  refine ⟨k,hk,by dsimp [k];omega,?_⟩
  intro H X hX
  let orig := physicalFailures (fun i => 3^b*A^(2^m*(v+N*i))-D)
        (fun i => 3^c*A^(2^m*(v+N*i))-E) (m+3+H) X
  have hset : orig=SymbolicPreparedFailureMassNow.failures Q s H X := by
    ext i
    have hr : other s (Q i)=(g (v+N*i):ℤ) := by
      change 3^k*(f (v+N*i):ℤ)+e=(g (v+N*i):ℤ)
      exact (hrel _).symm
    simp only [orig,physicalFailures,SymbolicPreparedFailureMassNow.failures,Finset.mem_filter]
    rw [show m+3+H=H+(m+3) by omega]
    simp only [iterate_add_apply]
    change (i ∈ Finset.range X ∧ shortcutStep^[H] (f (v+N*i)) ≠ shortcutStep^[H] (g (v+N*i))) ↔ _ ∧ SymbolicAffineMerger.step^[H] (f (v+N*i):ℤ) ≠ SymbolicAffineMerger.step^[H] (other s (Q i))
    rw [hr,natCast_shortcutIterate hstep,natCast_shortcutIterate hstep] <;> simp
  change L H (k:ℝ) ≤ ((orig.card:ℝ)/(X:ℝ))+2*(2:ℝ)^H/(X:ℝ) ∧
    ∀ r : ℝ, 0<r → r≤1 → 1 ≤ ((orig.card:ℝ)/(X:ℝ))+2*(2:ℝ)^H/(X:ℝ)+r^(c-b-(m+3))*tilt r^H
  rw [hset]
  have hm := SymbolicPreparedFailureMassNow.actual_mass_lower Q hδ (delta_injective Q hδ) s H X hX
  constructor
  · exact (absorbed_lower_positive_gap H s).trans hm
  · intro r hr hr1
    have hh := hit_tilt_gap r hr hr1 H (c-b-(m+3)) s hk
    linarith

private theorem L_mono (H : ℕ) (x y : ℝ) (hx : 0≤x) (hxy : x≤y) :
    L H x ≤ L H y := by
  have hy : 0≤y := hx.trans hxy
  let C : ℝ := 3*(H:ℝ)+1
  have hC : 0<C := by dsimp [C];positivity
  have hxp : 0<x^2+C := by positivity
  have hyp : 0<y^2+C := by positivity
  unfold L
  rw [show x^2+3*(H:ℝ)+1=x^2+C by dsimp [C];ring,show y^2+3*(H:ℝ)+1=y^2+C by dsimp [C];ring]
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hxp) (Real.sqrt_pos.2 hyp)).2
  have hdiff : 0≤y^2-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx hy)]
  have hs : (x*Real.sqrt (y^2+C))^2 ≤ (y*Real.sqrt (x^2+C))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hyp.le,Real.sq_sqrt hxp.le]
    nlinarith [mul_nonneg hdiff hC.le]
  by_contra! hn
  have hp : 0 < (x*Real.sqrt (y^2+C)-y*Real.sqrt (x^2+C)) *
      (x*Real.sqrt (y^2+C)+y*Real.sqrt (x^2+C)) := by
    apply mul_pos (sub_pos.mpr hn)
    have h0 : 0≤y*Real.sqrt (x^2+C) := by positivity
    linarith
  nlinarith only [hp,hs]

open PureIntegerRelayTail (a)
local notation "gradeP" => PurePreparedDensityFiniteNow.grade

/-- Actual lower prepared contact, with n allowed to grow with the
segment size. A gap n-(m+7) comparable to sqrt(H) gives a nonvanishing
failure bound, before any original rank purchases are attempted. -/
theorem lower_gap_tail (m r N n H X : ℕ)
    (hn : m+7≤n) (hroom : n≤a r) (hN : N%2=1) (hX : 0<X) :
    let frac := ((physicalFailures (fun i => 3^(a (gradeP m r N i)-4)-1)
      (fun i => 3^(a (gradeP m r N i)-n)-1) (m+3+H) X).card:ℝ)/(X:ℝ)
    L H ((n-(m+7):ℕ):ℝ) ≤ frac+2*(2:ℝ)^H/(X:ℝ) ∧
    ∀ z : ℝ, 0<z → z≤1 →
      1 ≤ frac+2*(2:ℝ)^H/(X:ℝ)+z^(n-(m+7))*tilt z^H := by
  have hb : 1 ≤ (3:ℕ)^(a r-n) := by
    have h : 0<(3:ℕ)^(a r-n) := by positivity
    omega
  have hc : 1 ≤ (3:ℕ)^(a r-4) := by
    have h : 0<(3:ℕ)^(a r-4) := by positivity
    omega
  obtain ⟨q,hq,_,hall⟩ := prepared_gap_tail (3^66) ((3^66-1)/8)
    (a r-n) (a r-4) 1 1 m 0 N (by decide +kernel) (by decide +kernel)
    hb hc (by decide) (by decide) (by omega) hN
  have he1 (i : ℕ) : a (gradeP m r N i)-4=a r-4+66*(2^m*(0+N*i)) := by
    have hg : gradeP m r N i=r+2^m*(N*i) := by unfold PurePreparedDensityFiniteNow.grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have he2 (i : ℕ) : a (gradeP m r N i)-n=a r-n+66*(2^m*(0+N*i)) := by
    have hg : gradeP m r N i=r+2^m*(N*i) := by unfold PurePreparedDensityFiniteNow.grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have e1 : (fun i => (3:ℕ)^(a (gradeP m r N i)-4)-1) =
      (fun i => 3^(a r-4)*(3^66)^(2^m*(0+N*i))-1) := by
    funext i
    rw [he1,pow_add,pow_mul]
  have e2 : (fun i => (3:ℕ)^(a (gradeP m r N i)-n)-1) =
      (fun i => 3^(a r-n)*(3^66)^(2^m*(0+N*i))-1) := by
    funext i
    rw [he2,pow_add,pow_mul]
  have hg : a r-4-(a r-n)-(m+3)=n-(m+7) := by omega
  have hq' : ((n-(m+7):ℕ):ℝ)≤(q:ℝ) := by rw [hg] at hq;exact_mod_cast hq
  have hh := hall H X hX
  dsimp only at hh ⊢
  rw [e1,e2,physicalFailures_comm] 
  constructor
  · exact (L_mono H _ _ (by positivity) hq').trans hh.1
  · rw [hg] at hh
    exact hh.2

#print axioms lower_gap_tail
#print axioms first_zero_hit_tilt
#print axioms prepared_gap_tail
end
end CollatzConjecture.PreparedSeparatedGapNow
