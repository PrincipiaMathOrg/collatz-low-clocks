import Collatz.Community.Ledger.PreparedPureUpperSharpNow
namespace CollatzConjecture.PreparedUpperDeepConditioningNow
open Function SymbolicAffineFairBits SymbolicFiniteFailureNow SymbolicSurvivalDirectNow
open SymbolicAffineMerger (step)
open PreparedPureUpperSharpNow (U R upper_prefix)
open PureUpperMersenneEntry (b)
open PreparedActualTailNow
open private step_even step_odd from Collatz.Community.Ledger.SymbolicAffineMerger
open private delta_injective from Collatz.Community.Ledger.PreparedPureUpperSharpNow
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
private theorem halve (m : ℕ) (x : ℤ) : step^[m] (2^m*x)=x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply,pow_succ]
    rw [show (2:ℤ)^m*2*x=2*(2^m*x) by ring,step_even]
    exact ih
private theorem six (x : ℤ) : step^[6] (64*x+6)=9*x+1 := by
  have h1 : step (64*x+6)=32*x+3 := by rw [show 64*x+6=2*(32*x+3) by ring,step_even]
  have h2 : step (32*x+3)=48*x+5 := by rw [show 32*x+3=2*(16*x+1)+1 by ring,step_odd];ring
  have h3 : step (48*x+5)=72*x+8 := by rw [show 48*x+5=2*(24*x+2)+1 by ring,step_odd];ring
  have h4 : step (72*x+8)=36*x+4 := by rw [show 72*x+8=2*(36*x+4) by ring,step_even]
  have h5 : step (36*x+4)=18*x+2 := by rw [show 36*x+4=2*(18*x+2) by ring,step_even]
  have h6 : step (18*x+2)=9*x+1 := by rw [show 18*x+2=2*(9*x+1) by ring,step_even]
  change step (step (step (step (step (step (64*x+6))))))=9*x+1
  rw [h1,h2,h3,h4,h5,h6]
private theorem rise (j : ℕ) (x : ℤ) :
    step^[2*j+6] ((2:ℤ)^(2*j+6)*x+6)=3^(j+2)*x+1 := by
  induction j generalizing x with
  | zero => norm_num at ⊢; exact six x
  | succ j ih =>
    have hj : 2*(j+1)+6=2+(2*j+6) := by omega
    rw [hj,Function.iterate_add_apply]
    have he : (2:ℤ)^(2+(2*j+6))*x=2^(2*j+6)*(4*x) := by rw [pow_add];norm_num;ring
    rw [he,ih (4*x)]
    have h1 : step (3^(j+2)*(4*x)+1)=6*3^(j+2)*x+2 := by
      rw [show (3:ℤ)^(j+2)*(4*x)+1=2*(2*3^(j+2)*x)+1 by ring,step_odd];ring
    have h2 : step (6*3^(j+2)*x+2)=3^(j+1+2)*x+1 := by
      rw [show 6*(3:ℤ)^(j+2)*x+2=2*(3^(j+2)*3*x+1) by ring,step_even]
      rw [show j+1+2=j+2+1 by omega]
      simp only [pow_succ]
    change step (step (3^(j+2)*(4*x)+1))=3^(j+1+2)*x+1
    rw [h1,h2]
private def f (t : ℕ) : ℤ := shortcutStep^[3] (U t)
private theorem f_delta : Delta f := by
  have hf : ∀ i : ℕ, (2:ℤ)^(0+3)*f i=((3:ℕ)^(b 0+1):ℤ)*((3:ℕ)^42:ℤ)^(2^0*i)+(-49) := by
    intro i
    have h := (upper_prefix i).2
    have he : b i+1=(b 0+1)+42*i := by unfold b;omega
    rw [he,pow_add,pow_mul] at h
    simpa [f,sub_eq_add_neg] using h
  have hodd : (3:ℕ)^(b 0+1)%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  exact PreparedQuotientPhase.quotient_delta (3^42) ((3^42-1)/8) (3^(b 0+1)) 0 (-49) f
    (by decide +kernel) (by decide +kernel) hodd hf
/-- One explicit dyadic residue, independently of the odd stride, exhibits a
large prepared exponent gap. The same prefix will serve a whole donor menu. -/
theorem lifted_upper_prefix (j : ℕ) :
    ∃ r : ℕ, r<2^(2*j+6) ∧ ∀ N : ℕ, N%2=1 →
    ∃ F : ℕ → ℤ, Delta F ∧ ∀ i : ℕ,
      (shortcutStep^[3+(2*j+6)] (U (r+2^(2*j+6)*N*i)):ℤ)=F i ∧
      (shortcutStep^[3+(2*j+6)] (R (r+2^(2*j+6)*N*i)):ℤ)=3^(j+2)*F i+1 ∧
      (3:ℤ)^(b (r+2^(2*j+6)*N*i)+1)=49+2^(3+(2*j+6))*F i := by
  let m := 2*j+6
  obtain ⟨r,hr,hlift⟩ := PreparedQuotientPhase.lift_progression f f_delta 0 m
  refine ⟨r,hr,?_⟩
  intro N hN
  let t := fun i : ℕ => r+2^m*N*i
  let F : ℕ → ℤ := fun i => f (t i)/2^m
  have hp : (2:ℤ)^m≠0 := by positivity
  have hF (i : ℕ) : f (t i)=2^m*F i := by
    obtain ⟨k,hk⟩ := hlift (N*i)
    have he : t i=r+2^m*(N*i) := by dsimp [t];ring
    rw [zero_add] at hk
    dsimp [F]
    rw [he]
    change f (r+2^m*(N*i)) = 2^m*(f (r+2^m*(N*i))/2^m)
    rw [hk,Int.mul_ediv_cancel_left _ hp]
  have hδ : Delta F := by
    intro h i
    obtain ⟨u,hu,he⟩ := delta_stride f f_delta (m+h) (t i) N
    have ht : t (i+2^h)=t i+2^(m+h)*N := by dsimp [t];rw [pow_add];ring
    rw [←ht,hF,hF,pow_add] at he
    have hfinal := mul_left_cancel₀ hp (show (2:ℤ)^m*F (i+2^h)=2^m*(F i+2^h*u) by
      linear_combination he)
    exact ⟨u,hu.trans (by exact_mod_cast hN),hfinal⟩
  refine ⟨F,hδ,?_⟩
  intro i
  have hstep : ∀ n : ℕ, step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := step) (fun _ => rfl)
  have hU : (shortcutStep^[3+m] (U (t i)):ℤ)=F i := by
    rw [show 3+m=m+3 by omega,Function.iterate_add_apply]
    rw [←natCast_shortcutIterate hstep]
    change step^[m] (f (t i))=F i
    rw [hF,halve]
  have hR : (shortcutStep^[3+m] (R (t i)):ℤ)=3^(j+2)*F i+1 := by
    rw [show 3+m=m+3 by omega,Function.iterate_add_apply]
    rw [←natCast_shortcutIterate hstep]
    have hcast : (shortcutStep^[3] (R (t i)):ℤ)=f (t i)+6 := by
      have h := (upper_prefix (t i)).1
      change (shortcutStep^[3] (R (t i)):ℤ)=(shortcutStep^[3] (U (t i)):ℤ)+6
      exact_mod_cast h
    rw [hcast,hF]
    exact rise j (F i)
  change (shortcutStep^[3+m] (U (t i)):ℤ)=F i ∧
    (shortcutStep^[3+m] (R (t i)):ℤ)=3^(j+2)*F i+1 ∧
    (3:ℤ)^(b (t i)+1)=49+2^(3+m)*F i
  refine ⟨hU,hR,?_⟩
  have h := (upper_prefix (t i)).2
  change (8:ℤ)*f (t i)=3^(b (t i)+1)-49 at h
  rw [hF] at h
  rw [show (2:ℤ)^(3+m)=8*2^m by rw [pow_add]; norm_num]
  linear_combination -h
theorem prescribed_upper_deep_failure (j : ℕ) :
    ∃ r : ℕ, r<2^(2*j+6) ∧ ∀ N H X : ℕ, N%2=1 → 0<X →
      L H ((j+2:ℕ):ℝ) ≤
        ((physicalFailures (fun i => U (r+2^(2*j+6)*N*i))
          (fun i => R (r+2^(2*j+6)*N*i)) (3+(2*j+6)+H) X).card:ℝ)/(X:ℝ)
          +2*(2:ℝ)^H/(X:ℝ) := by
  obtain ⟨r,hr,hprefix⟩ := lifted_upper_prefix j
  refine ⟨r,hr,?_⟩
  intro N H X hN hX
  obtain ⟨F,hδ,hFR⟩ := hprefix N hN
  let m := 2*j+6
  let t := fun i : ℕ => r+2^m*N*i
  let s : State := (j+2,1)
  have hstep : ∀ n : ℕ, step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := step) (fun _ => rfl)
  have hU (i : ℕ) : (shortcutStep^[3+m] (U (t i)):ℤ)=F i := (hFR i).1
  have hR (i : ℕ) : (shortcutStep^[3+m] (R (t i)):ℤ)=other s (F i) := (hFR i).2.1
  have hset : physicalFailures (fun i => U (t i)) (fun i => R (t i)) (3+m+H) X =
      SymbolicPreparedFailureMassNow.failures F s H X := by
    ext i
    simp only [physicalFailures,SymbolicPreparedFailureMassNow.failures,Finset.mem_filter]
    have hpU : shortcutStep^[3+m+H] (U (t i)) =
        shortcutStep^[H] (shortcutStep^[3+m] (U (t i))) := by
      rw [show 3+m+H=H+(3+m) by omega,Function.iterate_add_apply]
    have hpR : shortcutStep^[3+m+H] (R (t i)) =
        shortcutStep^[H] (shortcutStep^[3+m] (R (t i))) := by
      rw [show 3+m+H=H+(3+m) by omega,Function.iterate_add_apply]
    have hu' : step^[H] (F i) =
        (shortcutStep^[H] (shortcutStep^[3+m] (U (t i))):ℤ) := by
      rw [←hU i,natCast_shortcutIterate hstep]
    have hr' : step^[H] (other s (F i)) =
        (shortcutStep^[H] (shortcutStep^[3+m] (R (t i))):ℤ) := by
      rw [←hR i,natCast_shortcutIterate hstep]
    rw [hpU,hpR,hu',hr']
    simp
  change L H ((j+2:ℕ):ℝ) ≤ ((physicalFailures (fun i => U (t i)) (fun i => R (t i)) (3+m+H) X).card:ℝ)/(X:ℝ)+2*(2:ℝ)^H/(X:ℝ)
  rw [hset]
  have hlo := absorbed_lower_positive_gap H s
  change L H ((j+2:ℕ):ℝ) ≤ surv absorb H s at hlo
  exact hlo.trans (SymbolicPreparedFailureMassNow.actual_mass_lower F hδ (delta_injective F hδ) s H X hX)
#print axioms lifted_upper_prefix
#print axioms prescribed_upper_deep_failure
end
end CollatzConjecture.PreparedUpperDeepConditioningNow
