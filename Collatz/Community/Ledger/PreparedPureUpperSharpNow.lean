import Collatz.Community.Ledger.PreparedActualTailNow
import Collatz.Community.Ledger.PureUpperMersenneEntry
namespace CollatzConjecture.PreparedPureUpperSharpNow
open Function
open PureUpperMersenneEntry (b)
open PreparedActualTailNow SymbolicAffineFairBits SymbolicFiniteFailureNow SymbolicSurvivalDirectNow
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
private theorem step_three (k : ℕ) : shortcutStep^[3] (8*k+2)=3*k+1 := by
  have e1 : shortcutStep (8*k+2)=4*k+1 := by rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have e2 : shortcutStep (4*k+1)=6*k+2 := by rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  have e3 : shortcutStep (6*k+2)=3*k+1 := by rw [shortcutStep_eq_ite_mod]; split_ifs <;> omega
  change shortcutStep (shortcutStep (shortcutStep (8*k+2)))=3*k+1
  rw [e1,e2,e3]
private theorem pow_mod_eight (n : ℕ) (h : n%2=1) : (3:ℕ)^n%8=3 := by
  have hh : ∀ k : ℕ, (9:ℕ)^k%8=1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ,Nat.mul_mod,ih]
  conv_lhs => rw [show n=2*(n/2)+1 by omega,pow_succ,pow_mul,Nat.mul_mod]
  change ((9^(n/2)%8)*(3%8))%8=3
  rw [hh]

def U (t : ℕ) : ℕ := 3^(b t)-17
def R (t : ℕ) : ℕ := 3^(b t)-1
theorem upper_prefix (t : ℕ) :
    shortcutStep^[3] (R t)=shortcutStep^[3] (U t)+6 ∧
    (8:ℤ)*(shortcutStep^[3] (U t):ℤ)=3^(b t+1)-49 := by
  have hb : b t%2=1 := by unfold b;omega
  have hp : (3:ℕ)^(b t)%8=3 := pow_mod_eight (b t) hb
  have hlo : 19 ≤ (3:ℕ)^(b t) := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ (3:ℕ)) (show 3 ≤ b t by unfold b;omega)
    omega
  let k := ((3:ℕ)^(b t)-19)/8
  have hk : (3:ℕ)^(b t)=8*k+19 := by dsimp [k]; omega
  have hu : U t=8*k+2 := by unfold U;omega
  have hr : R t=8*(k+2)+2 := by unfold R;omega
  rw [hu,hr,step_three,step_three]
  constructor
  · omega
  · have h : (3:ℤ)^(b t)=8*(k:ℤ)+19 := by exact_mod_cast hk
    rw [pow_succ,h]
    push_cast
    ring
private theorem delta_injective (f : ℕ→ℤ) (h : Delta f) : Injective f := by
  intro i j hij
  let H := i+j+1
  have room : ∀ n : ℕ, n < (2:ℕ)^(n+1) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+1=(n+1)+1 by omega,pow_succ]
      omega
  have hi : i < (2:ℕ)^H := by
    exact (room i).trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (by dsimp [H];omega))
  have hj : j < (2:ℕ)^H := by
    exact (room j).trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (by dsimp [H];omega))
  have hr := (delta_residue_iff f h H i j).mp ⟨0,by simpa using hij⟩
  rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hr
private theorem six_tail (H : ℕ) (hH : 0 < H) :
    1/Real.sqrt (3*(H:ℝ)) ≤ surv absorb H (0,6) := by
  cases H with
  | zero => omega
  | succ H =>
    cases H with
    | zero =>
      have hs := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 3 by norm_num)
      have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
      have hh : (1:ℝ)/Real.sqrt 3 ≤ 1 := by
        apply (div_le_iff₀ h3).2
        rw [Real.sqrt_one] at hs
        simpa using hs
      have he : surv absorb 1 (0,6)=1 := by norm_num [surv,absorb,next]
      simpa [he] using hh
    | succ n =>
      have he : surv absorb (n+1+1) (0,6)=
          ((surv absorb n (1,5)+surv absorb n (1,-4))/2+
           (surv absorb n (1,14)+surv absorb n (1,-13))/2)/2 := by
        norm_num [surv,absorb,next]
      have h1 := absorbed_lower_positive_gap n (1,5)
      have h2 := absorbed_lower_positive_gap n (1,-4)
      have h3 := absorbed_lower_positive_gap n (1,14)
      have h4 := absorbed_lower_positive_gap n (1,-13)
      change L n 1 ≤ _ at h1 h2 h3 h4
      have hl : L n 1 ≤ surv absorb (n+1+1) (0,6) := by rw [he];linarith
      apply le_trans _ hl
      unfold L
      apply div_le_div_of_nonneg_left (by norm_num)
        (Real.sqrt_pos.2 (by positivity))
      apply Real.sqrt_le_sqrt
      push_cast
      nlinarith
theorem upper_sharp_odd (r N H X : ℕ) (hN : N%2=1) (hH : 0 < H) (hX : 0 < X) :
      1/Real.sqrt (3*(H:ℝ)) ≤
        ((physicalFailures (fun i => U (r+N*i)) (fun i => R (r+N*i)) (3+H) X).card:ℝ)/(X:ℝ)
          +2*(2:ℝ)^H/(X:ℝ) ∧
      ((physicalFailures (fun i => U (r+N*i)) (fun i => R (r+N*i)) (3+H) X).card:ℝ)/(X:ℝ)
        ≤ SymbolicMergerTailNow.C (0,6)/Real.sqrt (H:ℝ)+(2:ℝ)^H/(X:ℝ) := by
  let s : State := (0,6)
  let f : ℕ → ℤ := fun i => shortcutStep^[3] (U (r+i))
  have hf : ∀ i : ℕ, (2:ℤ)^(0+3)*f i=((3:ℕ)^(b r+1):ℤ)*((3:ℕ)^42:ℤ)^(2^0*i)+(-49) := by
    intro i
    have h := (upper_prefix (r+i)).2
    have he : b (r+i)+1=(b r+1)+42*i := by unfold b;omega
    rw [he,pow_add,pow_mul] at h
    simpa [f,sub_eq_add_neg] using h
  have hodd : (3:ℕ)^(b r+1)%2=1 :=
    Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hδ : Delta f := PreparedQuotientPhase.quotient_delta (3^42) ((3^42-1)/8) (3^(b r+1)) 0 (-49) f
    (by decide +kernel) (by decide +kernel) hodd hf
  let F : ℕ→ℤ := fun i => f (0+N*i)
  have hδ' : Delta F := odd_stride f hδ 0 N hN
  have hF : Injective F := delta_injective F hδ'
  have hstep : ∀ n : ℕ, SymbolicAffineMerger.step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := SymbolicAffineMerger.step) (fun _ => rfl)
  have hset : physicalFailures (fun i => U (r+N*i)) (fun i => R (r+N*i)) (3+H) X =
      SymbolicPreparedFailureMassNow.failures F s H X := by
    ext i
    have hF' : F i=(shortcutStep^[3] (U (r+N*i)):ℤ) := by simp [F,f]
    have hr : other s (F i)=(shortcutStep^[3] (R (r+N*i)):ℤ) := by
      rw [hF']
      have h := (upper_prefix (r+N*i)).1
      simp only [s,other,pow_zero,one_mul]
      exact_mod_cast h.symm
    simp only [physicalFailures,SymbolicPreparedFailureMassNow.failures,Finset.mem_filter]
    rw [show 3+H=H+3 by omega,iterate_add_apply,iterate_add_apply]
    change _ ∧ _ ↔ _ ∧ SymbolicAffineMerger.step^[H] (F i) ≠ SymbolicAffineMerger.step^[H] (other s (F i))
    rw [hr,hF',natCast_shortcutIterate hstep,natCast_shortcutIterate hstep] <;> simp
  rw [hset]
  have lo := SymbolicPreparedFailureMassNow.actual_mass_lower F hδ' hF s H X hX
  have hi := SymbolicPreparedFailureMassNow.actual_mass_upper F hδ' s H X hX
  exact ⟨(six_tail H hH).trans lo,hi.trans (add_le_add (SymbolicMergerTailNow.upper s H hH) (le_refl _))⟩
#print axioms upper_prefix
#print axioms upper_sharp_odd
end
end CollatzConjecture.PreparedPureUpperSharpNow
