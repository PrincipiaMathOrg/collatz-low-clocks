import Collatz.Community.Ledger.WeightedCentreAffineRawScheduleNow

namespace CollatzConjecture.WeightedCentreAffineRawRoutesNow
open WeightedCentreRawScheduleNow (Cash)
open WeightedCentreAffineRawScheduleNow (StrictOrder least_strict budget_of_reduced)
open WeightedCentreWholeAffineRawCashNow (Budget coeff)
open WeightedCentreFixedTerminalAffineNow
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private theorem pow_div (s : ℕ) (h : 41 ≤ s) : (2 : ℕ)^41 ∣ (2 : ℕ)^s := by
  refine ⟨2^(s-41), ?_⟩
  calc
    (2 : ℕ)^s = 2^(41+(s-41)) := congrArg (fun a : ℕ => (2 : ℕ)^a) (by omega)
    _ = _ := pow_add _ _ _

private theorem precision_ge (three r : Bool) : 5≤precision three r := by
  cases three <;> cases r <;> decide

/-- Exact reduced cash and strict slope order, live child one. -/
theorem schedule_one (three r : Bool) (p J dL dU : ℕ)
    (hp : p≤12) (hJ : 20≤J) (hdL : 101≤dL) (hdU : 101≤dU) :
    ∃ n u R : ℕ, 41≤n ∧ 41≤u ∧
      R=max (2*n+precision three r) (u+precision three r) ∧
      Budget three r true false 2 1 7 R p J dL dU
        (2^(3*n)*3^(R-2*n-precision three r)) (2^u*3^(R-u-precision three r)) := by
  let Q := precision three r
  let CL := coeff three r true 1
  let CU := coeff three r false 1
  have hCL : 0<CL := by dsimp [CL,coeff];cases three <;> cases r <;> decide
  obtain ⟨n,u,hn,hu,cl,cu,ord,_⟩ :=
    least_strict (2*2^(dL+J)*CL) (3^(p+Q)) (2*2^(dU+J)*CU) (3^(p+Q))
      CL CU 8 9 2 3 6 2 41 (by decide) (by decide) (by decide) (by decide)
      (by positivity) (by positivity) hCL (by decide) (by decide)
  let eL := 2*n+Q
  let eU := u+Q
  let R := max eL eU
  have p8 : (2:ℕ)^(3*n)=8^n := by simp only [pow_mul,show (2:ℕ)^3=8 by decide]
  have p9 : (3:ℕ)^(2*n)=9^n := by simp only [pow_mul,show (3:ℕ)^2=9 by decide]
  have cl' : 2*2^(dL+J)*coeff three r true (2^(3*n))<1*3^(p+eL) := calc
    _ = (2*2^(dL+J)*CL)*8^n := by rw [p8];dsimp [CL,coeff];ring
    _ < 3^(p+Q)*9^n := cl
    _ = _ := by rw [←p9,←pow_add,one_mul];dsimp [eL];congr 1;omega
  have cu' : 2*2^(dU+J)*coeff three r false (2^u)<1*3^(p+eU) := calc
    _ = (2*2^(dU+J)*CU)*2^u := by dsimp [CU,coeff];ring
    _ < 3^(p+Q)*3^u := cu
    _ = _ := by dsimp [eU];rw [one_mul,←pow_add];congr 1;omega
  have ord' : coeff three r false (2^u)*3^eL<coeff three r true (2^(3*n))*3^eU := calc
    _ = (CU*2^u*9^n)*3^Q := by dsimp [eL,CU,coeff];rw [pow_add,p9];ring
    _ < (CL*8^n*3^u)*3^Q := Nat.mul_lt_mul_of_pos_right ord (by positivity)
    _ = _ := by dsimp [eU,CL,coeff];rw [pow_add,p8];ring
  have bu := budget_of_reduced three r true false 2 1 7 R p J dL dU
    (2^(3*n)) (2^u) eL eU (by decide) (by decide) hp hJ hdL hdU
    (le_max_left _ _) (le_max_right _ _) (pow_div _ (by omega)) (pow_div _ hu) cl' cu' ord'
  refine ⟨n,u,R,hn,hu,rfl,?_⟩
  dsimp only [eL,eU,Q] at bu
  simpa only [show R-(2*n+precision three r)=R-2*n-precision three r by omega,
    show R-(u+precision three r)=R-u-precision three r by omega] using bu

/-- Exact reduced cash and strict slope order, both -1 fixed points. -/
theorem schedule_two (three r : Bool) (p J dL dU : ℕ)
    (hp : p≤12) (hJ : 20≤J) (hdL : 101≤dL) (hdU : 101≤dU) :
    ∃ n u R : ℕ, 41≤n ∧ 41≤u ∧
      R=max (n+precision three r) (u+precision three r) ∧
      Budget three r false false 1 4 4 R p J dL dU
        (2^n*3^(R-n-precision three r)) (4*2^u*3^(R-u-precision three r)) := by
  let Q := precision three r
  let CL := coeff three r false 1
  let CU := 4*CL
  have hCL : 0<CL := by dsimp [CL,coeff];cases three <;> cases r <;> decide
  obtain ⟨n,u,hn,hu,cl,cu,ord,_⟩ :=
    least_strict (2^(dL+J)*CL) (4*3^(p+Q)) (2^(dU+J)*CU) (4*3^(p+Q))
      CL CU 2 3 2 3 2 2 41 (by decide) (by decide) (by decide) (by decide)
      (by positivity) (by positivity) hCL (by decide) (by decide)
  let eL := n+Q
  let eU := u+Q
  let R := max eL eU
  have cl' : 1*2^(dL+J)*coeff three r false (2^n)<4*3^(p+eL) := calc
    _ = (2^(dL+J)*CL)*2^n := by dsimp [CL,coeff];ring
    _ < (4*3^(p+Q))*3^n := cl
    _ = _ := by rw [mul_assoc,←pow_add];dsimp [eL];rw [show p+Q+n=p+(n+Q) by omega]
  have cu' : 1*2^(dU+J)*coeff three r false (4*2^u)<4*3^(p+eU) := calc
    _ = (2^(dU+J)*CU)*2^u := by dsimp [CU,CL,coeff];ring
    _ < (4*3^(p+Q))*3^u := cu
    _ = _ := by rw [mul_assoc,←pow_add];dsimp [eU];rw [show p+Q+u=p+(u+Q) by omega]
  have ord' : coeff three r false (4*2^u)*3^eL<coeff three r false (2^n)*3^eU := calc
    _ = (CU*2^u*3^n)*3^Q := by dsimp [eL,CU,CL,coeff];rw [pow_add];ring
    _ < (CL*2^n*3^u)*3^Q := Nat.mul_lt_mul_of_pos_right ord (by positivity)
    _ = _ := by dsimp [eU,CL,coeff];rw [pow_add];ring
  have hdivU : 2^41∣4*2^u := by
    obtain ⟨v,hv⟩ := pow_div u hu
    exact ⟨4*v,by rw [hv];ring⟩
  have bu := budget_of_reduced three r false false 1 4 4 R p J dL dU
    (2^n) (4*2^u) eL eU (by decide) (by decide) hp hJ hdL hdU
    (le_max_left _ _) (le_max_right _ _) (pow_div _ hn) hdivU cl' cu' ord'
  refine ⟨n,u,R,hn,hu,rfl,?_⟩
  dsimp only [eL,eU,Q] at bu
  simpa only [show R-(n+precision three r)=R-n-precision three r by omega,
    show R-(u+precision three r)=R-u-precision three r by omega] using bu

/-- Exact reduced cash and strict slope order for the third child:
forward reentry provides two lower/one upper initial trit credits. -/
theorem schedule_third (three r : Bool) (p J dL dU : ℕ)
    (hp : p≤12) (hJ : 20≤J) (hdL : 101≤dL) (hdU : 101≤dU) :
    ∃ n u R : ℕ, 41≤n ∧ 41≤u ∧
      R=max (n+precision three r-2) (2*u+precision three r-1) ∧
      Budget three r false true 2 1 9 R p J dL dU
        (2^n*3^(R+2-n-precision three r)) (2^(3*u)*3^(R+1-2*u-precision three r)) := by
  let Q := precision three r
  have hQ : 5≤Q := precision_ge three r
  let CL := 9*coeff three r false 1
  let CU := 3*coeff three r true 1
  have hCL : 0<CL := by dsimp [CL,coeff];cases three <;> cases r <;> decide
  obtain ⟨n,u,hn,hu,cl,cu,ord,_⟩ :=
    least_strict (2*2^(dL+J)*CL) (3^(p+Q)) (2*2^(dU+J)*CU) (3^(p+Q))
      CL CU 2 3 8 9 2 6 41 (by decide) (by decide) (by decide) (by decide)
      (by positivity) (by positivity) hCL (by decide) (by decide)
  let eL := n+Q-2
  let eU := 2*u+Q-1
  let R := max eL eU
  have hL : eL+2=n+Q := by dsimp [eL];omega
  have hU : eU+1=2*u+Q := by dsimp [eU];omega
  have p8 : (2:ℕ)^(3*u)=8^u := by simp only [pow_mul,show (2:ℕ)^3=8 by decide]
  have p9 : (3:ℕ)^(2*u)=9^u := by simp only [pow_mul,show (3:ℕ)^2=9 by decide]
  have cl' : 2*2^(dL+J)*coeff three r false (2^n)<1*3^(p+eL) := by
    have hh : (2*2^(dL+J)*coeff three r false (2^n))*9<(1*3^(p+eL))*9 := calc
      _ = (2*2^(dL+J)*CL)*2^n := by dsimp [CL,coeff];ring
      _ < 3^(p+Q)*3^n := cl
      _ = 3^(p+Q+n) := by rw [←pow_add]
      _ = 3^(p+eL+2) := by rw [show p+Q+n=p+eL+2 by omega]
      _ = _ := by rw [pow_add,one_mul];norm_num
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_right _ bad)) hh
  have cu' : 2*2^(dU+J)*coeff three r true (2^(3*u))<1*3^(p+eU) := by
    have hh : (2*2^(dU+J)*coeff three r true (2^(3*u)))*3<(1*3^(p+eU))*3 := calc
      _ = (2*2^(dU+J)*CU)*8^u := by rw [p8];dsimp [CU,coeff];ring
      _ < 3^(p+Q)*9^u := cu
      _ = 3^(p+Q+2*u) := by rw [←p9,←pow_add]
      _ = 3^(p+eU+1) := by rw [show p+Q+2*u=p+eU+1 by omega]
      _ = _ := by rw [pow_succ,one_mul]
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_right _ bad)) hh
  have ord' : coeff three r true (2^(3*u))*3^eL<coeff three r false (2^n)*3^eU := by
    have hh : (coeff three r true (2^(3*u))*3^eL)*27<
        (coeff three r false (2^n)*3^eU)*27 := calc
      _ = coeff three r true (2^(3*u))*(3^eL*3^3) := by norm_num <;> ring
      _ = coeff three r true (2^(3*u))*3^(eL+3) := by rw [pow_add]
      _ = (CU*8^u*3^n)*3^Q := by
        rw [show eL+3=1+(n+Q) by omega,pow_add,pow_add,p8]
        dsimp [CU,coeff];norm_num <;> ring
      _ < (CL*2^n*9^u)*3^Q := Nat.mul_lt_mul_of_pos_right ord (by positivity)
      _ = coeff three r false (2^n)*3^(eU+3) := by
        rw [show eU+3=2+(2*u+Q) by omega,pow_add,pow_add,p9]
        dsimp [CL,coeff];norm_num <;> ring
      _ = coeff three r false (2^n)*(3^eU*3^3) := by rw [pow_add]
      _ = _ := by norm_num <;> ring
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_right _ bad)) hh
  have bu := budget_of_reduced three r false true 2 1 9 R p J dL dU
    (2^n) (2^(3*u)) eL eU (by decide) (by decide) hp hJ hdL hdU
    (le_max_left _ _) (le_max_right _ _) (pow_div _ hn) (pow_div _ (by omega)) cl' cu' ord'
  have hrL : R-eL=R+2-n-Q := by have h : eL≤R := le_max_left _ _;dsimp [eL] at h ⊢;omega
  have hrU : R-eU=R+1-2*u-Q := by have h : eU≤R := le_max_right _ _;dsimp [eU] at h ⊢;omega
  refine ⟨n,u,R,hn,hu,rfl,?_⟩
  rw [hrL,hrU] at bu
  exact bu

#print axioms schedule_one
#print axioms schedule_two
#print axioms schedule_third
end CollatzConjecture.WeightedCentreAffineRawRoutesNow
