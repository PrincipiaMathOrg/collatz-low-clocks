import Collatz.Community.Ledger.WeightedCentreSteeringCoreNow

namespace CollatzConjecture.WeightedCentreBalancedPolicyNow
open WeightedCentreSteeringCoreNow
set_option maxHeartbeats 4000000

/-- Deterministic balanced policy. This is an exact integer state map,
not a fixed trajectory or a census of the pure grades. -/
def F (d : ℤ) : ℤ :=
  if d%3=0 then 2*d/3 else
  if d%9=1 then (4*d-1)/3 else
  if d%9=4 then (8*d-5)/9 else
  if d%9=7 then (8*d-2)/9 else
  if d%9=8 then (4*d+1)/3 else
  if d%9=5 then (8*d+5)/9 else (8*d+2)/9

def slope (d : ℤ) : ℚ :=
  if d%3=0 then 2/3 else
  if d%9=1 ∨ d%9=8 then 4/3 else 8/9

theorem div3_row (d : ℤ) (h : d%3=0) :
    walk 1 ⟨0,d⟩ ⟨0,F d⟩ := by
  refine walk.cons (t := ⟨0,F d⟩) ?_ (walk.nil _)
  right; right; right
  change 0=0 ∧ 3*F d=2*d
  simp only [F,if_pos h]
  exact ⟨True.intro, by omega⟩

theorem row1 (d : ℤ) (h : d%9=1) :
    walk 2 ⟨0,d⟩ ⟨0,F d⟩ := by
  have h3 : d%3≠0 := by omega
  simp only [F,if_neg h3,if_pos h]
  refine walk.cons (t := ⟨-1,2*d+1⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨0,(4*d-1)/3⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  exact walk.nil _

theorem row4 (d : ℤ) (h : d%9=4) :
    walk 3 ⟨0,d⟩ ⟨0,F d⟩ := by
  have h3 : d%3≠0 := by omega
  have h1 : d%9≠1 := by omega
  simp only [F,if_neg h3,if_neg h1,if_pos h]
  refine walk.cons (t := ⟨-1,2*d+1⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨-1,(4*d+2)/3⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨0,(8*d-5)/9⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  exact walk.nil _

theorem row7 (d : ℤ) (h : d%9=7) :
    walk 3 ⟨0,d⟩ ⟨0,F d⟩ := by
  have h3 : d%3≠0 := by omega
  have h1 : d%9≠1 := by omega
  have h4 : d%9≠4 := by omega
  simp only [F,if_neg h3,if_neg h1,if_neg h4,if_pos h]
  refine walk.cons (t := ⟨-1,2*d+1⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨0,(4*d-1)/3⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨0,(8*d-2)/9⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  exact walk.nil _

theorem row8 (d : ℤ) (h : d%9=8) :
    walk 2 ⟨0,d⟩ ⟨0,F d⟩ := by
  have h3 : d%3≠0 := by omega
  have h1 : d%9≠1 := by omega
  have h4 : d%9≠4 := by omega
  have h7 : d%9≠7 := by omega
  simp only [F,if_neg h3,if_neg h1,if_neg h4,if_neg h7,if_pos h]
  refine walk.cons (t := ⟨1,2*d-1⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨0,(4*d+1)/3⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  exact walk.nil _

theorem row5 (d : ℤ) (h : d%9=5) :
    walk 3 ⟨0,d⟩ ⟨0,F d⟩ := by
  have h3 : d%3≠0 := by omega
  have h1 : d%9≠1 := by omega
  have h4 : d%9≠4 := by omega
  have h7 : d%9≠7 := by omega
  have h8 : d%9≠8 := by omega
  simp only [F,if_neg h3,if_neg h1,if_neg h4,if_neg h7,if_neg h8,if_pos h]
  refine walk.cons (t := ⟨1,2*d-1⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨1,(4*d-2)/3⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨0,(8*d+5)/9⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  exact walk.nil _

theorem row2 (d : ℤ) (h : d%9=2) :
    walk 3 ⟨0,d⟩ ⟨0,F d⟩ := by
  have h3 : d%3≠0 := by omega
  have h1 : d%9≠1 := by omega
  have h4 : d%9≠4 := by omega
  have h7 : d%9≠7 := by omega
  have h8 : d%9≠8 := by omega
  have h5 : d%9≠5 := by omega
  simp only [F,if_neg h3,if_neg h1,if_neg h4,if_neg h7,if_neg h8,if_neg h5]
  refine walk.cons (t := ⟨1,2*d-1⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨0,(4*d+1)/3⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  refine walk.cons (t := ⟨0,(8*d+2)/9⟩) ?_ ?_
  · norm_num [step,up,down] <;> omega
  exact walk.nil _

theorem policy_walk (d : ℤ) :
    ∃ H : ℕ, H≤3 ∧ walk H ⟨0,d⟩ ⟨0,F d⟩ := by
  by_cases h3 : d%3=0
  · exact ⟨1,by decide,div3_row d h3⟩
  rcases (show d%9=1 ∨ d%9=4 ∨ d%9=7 ∨ d%9=8 ∨ d%9=5 ∨ d%9=2 by omega) with h|h|h|h|h|h
  · exact ⟨2,by decide,row1 d h⟩
  · exact ⟨3,by decide,row4 d h⟩
  · exact ⟨3,by decide,row7 d h⟩
  · exact ⟨2,by decide,row8 d h⟩
  · exact ⟨3,by decide,row5 d h⟩
  · exact ⟨3,by decide,row2 d h⟩

theorem iterate_policy (n : ℕ) (d : ℤ) :
    ∃ H : ℕ, H≤3*n ∧ walk H ⟨0,d⟩ ⟨0,(F^[n]) d⟩ := by
  induction n generalizing d with
  | zero => exact ⟨0,by simp,walk.nil _⟩
  | succ n ih =>
    obtain ⟨H,hH,p⟩ := policy_walk d
    obtain ⟨J,hJ,q⟩ := ih (F d)
    refine ⟨H+J,by omega,?_⟩
    rw [Function.iterate_succ_apply]
    exact walk_trans p q

/-- The exact quotient maps used for the finite ternary cylinder law. -/
theorem quotient_rows (q : ℤ) :
    F (3*q)=2*q ∧ F (9*q+1)=12*q+1 ∧ F (9*q+4)=8*q+3 ∧
    F (9*q+7)=8*q+6 ∧ F (9*q+8)=12*q+11 ∧ F (9*q+5)=8*q+5 ∧
    F (9*q+2)=8*q+2 := by
  have h3 : (3*q)%3=0 := by omega
  have h1 : (9*q+1)%9=1 := by omega
  have h4 : (9*q+4)%9=4 := by omega
  have h7 : (9*q+7)%9=7 := by omega
  have h8 : (9*q+8)%9=8 := by omega
  have h5 : (9*q+5)%9=5 := by omega
  have h2 : (9*q+2)%9=2 := by omega
  have h13 : (9*q+1)%3≠0 := by omega
  have h43 : (9*q+4)%3≠0 := by omega
  have h73 : (9*q+7)%3≠0 := by omega
  have h83 : (9*q+8)%3≠0 := by omega
  have h53 : (9*q+5)%3≠0 := by omega
  have h23 : (9*q+2)%3≠0 := by omega
  simp only [F,h3,h1,h4,h7,h8,h5,h2,h13,h43,h73,h83,h53,h23,if_true,if_false]
  norm_num <;> omega

theorem positive (d : ℤ) (hd : 0<d) : 0<F d := by
  unfold F
  split <;> omega

theorem affine_error (d : ℤ) :
    |(F d:ℚ) - slope d * (d:ℚ)| ≤ 5/9 := by
  by_cases h3 : d%3=0
  · have he : 3*F d=2*d := by simp only [F,if_pos h3]; omega
    have he' : (3:ℚ)*(F d:ℚ)=2*(d:ℚ) := by exact_mod_cast he
    simp only [slope,if_pos h3]
    rw [abs_le]
    constructor <;> linarith
  rcases (show d%9=1 ∨ d%9=4 ∨ d%9=7 ∨ d%9=8 ∨ d%9=5 ∨ d%9=2 by omega) with h|h|h|h|h|h
  all_goals
    have hn : d%9≠1 ∨ d%9≠8 := by omega
  all_goals
    first
    | have he : 3*F d=4*d-1 := by simp only [F,if_neg h3,if_pos h]; omega
      have he' : (3:ℚ)*(F d:ℚ)=4*(d:ℚ)-1 := by exact_mod_cast he
      simp only [slope,if_neg h3,h,true_or,if_true]
      rw [abs_le]
      constructor <;> linarith
    | have h1 : d%9≠1 := by omega
      have h4 : d%9≠4 := by omega
      have h7 : d%9≠7 := by omega
      have he : 3*F d=4*d+1 := by simp only [F,if_neg h3,if_neg h1,if_neg h4,if_neg h7,if_pos h]; omega
      have he' : (3:ℚ)*(F d:ℚ)=4*(d:ℚ)+1 := by exact_mod_cast he
      simp only [slope,if_neg h3,h,false_or,or_true,if_true]
      rw [abs_le]
      constructor <;> linarith
    | have he : 9*F d=8*d-5 := by
        have h1 : d%9≠1 := by omega
        simp only [F,if_neg h3,if_neg h1,if_pos h]; omega
      have he' : (9:ℚ)*(F d:ℚ)=8*(d:ℚ)-5 := by exact_mod_cast he
      have hu : ¬ (d%9=1 ∨ d%9=8) := by omega
      simp only [slope,if_neg h3,if_neg hu]
      rw [abs_le]
      constructor <;> linarith
    | have he : 9*F d=8*d-2 := by
        have h1 : d%9≠1 := by omega
        have h4 : d%9≠4 := by omega
        simp only [F,if_neg h3,if_neg h1,if_neg h4,if_pos h]; omega
      have he' : (9:ℚ)*(F d:ℚ)=8*(d:ℚ)-2 := by exact_mod_cast he
      have hu : ¬ (d%9=1 ∨ d%9=8) := by omega
      simp only [slope,if_neg h3,if_neg hu]
      rw [abs_le]
      constructor <;> linarith
    | have he : 9*F d=8*d+5 := by
        have h1 : d%9≠1 := by omega
        have h4 : d%9≠4 := by omega
        have h7 : d%9≠7 := by omega
        have h8 : d%9≠8 := by omega
        simp only [F,if_neg h3,if_neg h1,if_neg h4,if_neg h7,if_neg h8,if_pos h]; omega
      have he' : (9:ℚ)*(F d:ℚ)=8*(d:ℚ)+5 := by exact_mod_cast he
      have hu : ¬ (d%9=1 ∨ d%9=8) := by omega
      simp only [slope,if_neg h3,if_neg hu]
      rw [abs_le]
      constructor <;> linarith
    | have he : 9*F d=8*d+2 := by
        have h1 : d%9≠1 := by omega
        have h4 : d%9≠4 := by omega
        have h7 : d%9≠7 := by omega
        have h8 : d%9≠8 := by omega
        have h5 : d%9≠5 := by omega
        simp only [F,if_neg h3,if_neg h1,if_neg h4,if_neg h7,if_neg h8,if_neg h5]; omega
      have he' : (9:ℚ)*(F d:ℚ)=8*(d:ℚ)+2 := by exact_mod_cast he
      have hu : ¬ (d%9=1 ∨ d%9=8) := by omega
      simp only [slope,if_neg h3,if_neg hu]
      rw [abs_le]
      constructor <;> linarith

#print axioms policy_walk
#print axioms iterate_policy
#print axioms quotient_rows
#print axioms positive
#print axioms affine_error
end CollatzConjecture.WeightedCentreBalancedPolicyNow
