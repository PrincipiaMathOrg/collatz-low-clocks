import Collatz.Community.Ledger.PureSignedOffsetBudget

namespace CollatzConjecture.PureSignedOffsetFiniteArrival
open Function ScaledSignedPeriodicPump PureSignedOffsetShape PureSignedOffsetBudget

private def excess (x : ℤ) : ℤ := -x-1

private theorem fixedIter (n : ℕ) : (step 1)^[n] (-1) = -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, show step 1 (-1) = -1 by decide, ih]

private theorem oneGrowth (x : ℤ) (start : x ≤ -2) (next : step 1 x ≤ -2) :
    2*(excess x)^2 ≤ (2:ℤ)^(5*(if x%2=0 then 1 else 0))*(excess (step 1 x))^2 := by
  by_cases even : x%2=0
  · have bound : excess x ≤ 4*excess (step 1 x) := by
      simp only [excess, step, even, if_true] at next ⊢
      omega
    have sum : 0 ≤ 4*excess (step 1 x)+excess x := by
      unfold excess
      omega
    have product := mul_nonneg (sub_nonneg.mpr bound) sum
    have square : 0 ≤ (excess (step 1 x))^2 := sq_nonneg _
    norm_num [even]
    nlinarith
  · have doubled : 2*excess (step 1 x) = 3*excess x := by
      simp only [step, even, if_false, excess, one_mul]
      omega
    have squared := congrArg (fun y : ℤ => y^2) doubled
    have square : 0 ≤ (excess x)^2 := sq_nonneg _
    norm_num [even]
    nlinarith

private theorem growth (n : ℕ) (x : ℤ) (start : x ≤ -2)
    (finish : (step 1)^[n] x ≤ -2) :
    (2:ℤ)^n*(excess x)^2 ≤ 2^(5*evenClocks n x)*(excess ((step 1)^[n] x))^2 := by
  induction n generalizing x with
  | zero => simp [evenClocks]
  | succ n ih =>
    rw [iterate_succ_apply] at finish ⊢
    have neg : step 1 x < 0 := by
      simpa using negative_iter 1 x (by omega)
    have next : step 1 x ≤ -2 := by
      by_contra h
      have eq : step 1 x = -1 := by omega
      rw [eq, fixedIter] at finish
      omega
    let bit : ℕ := if x%2=0 then 1 else 0
    have first := oneGrowth x start next
    have rest := ih (step 1 x) next finish
    calc
      _ = (2:ℤ)^n*(2*(excess x)^2) := by rw [pow_succ]; ring
      _ ≤ (2:ℤ)^n*(2^(5*bit)*(excess (step 1 x))^2) :=
        mul_le_mul_of_nonneg_left first (by positivity)
      _ = (2:ℤ)^(5*bit)*(2^n*(excess (step 1 x))^2) := by ring
      _ ≤ (2:ℤ)^(5*bit)*(2^(5*evenClocks n (step 1 x))*
          (excess ((step 1)^[n] (step 1 x)))^2) :=
        mul_le_mul_of_nonneg_left rest (by positivity)
      _ = _ := by rw [evenClocks, Nat.mul_add, pow_add]; unfold bit; ring

/-- If the signed run stays negative with few even steps and ends close enough
to zero, its final value is minus one. -/
theorem reachesFixed (A R : ℕ) (x : ℤ) (negative : x < 0)
    (time : 7*R+32 ≤ A) (evens : evenClocks A x ≤ R+6)
    (near : -((step 1)^[A] x) ≤ (2:ℤ)^R) :
    (step 1)^[A] x = -1 := by
  by_contra h
  have finalNeg := negative_iter A x negative
  have finish : (step 1)^[A] x ≤ -2 := by omega
  have start : x ≤ -2 := by
    by_contra hstart
    have eq : x = -1 := by omega
    rw [eq, fixedIter] at finish
    omega
  let j := evenClocks A x
  have index : 5*j+(2*R+1) ≤ A := by unfold j; omega
  have power : (2:ℤ)^(5*j+(2*R+1)) ≤ 2^A := by
    exact_mod_cast (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) index)
  have left : (2:ℤ)^A ≤ 2^A*(excess x)^2 := by
    have small : 1 ≤ excess x := by unfold excess; omega
    have square : 1 ≤ (excess x)^2 := by nlinarith [sq_nonneg (excess x-1)]
    simpa using mul_le_mul_of_nonneg_left square (show 0≤(2:ℤ)^A by positivity)
  have right : (excess ((step 1)^[A] x))^2 ≤ (2:ℤ)^(2*R) := by
    let w := excess ((step 1)^[A] x)
    have lower : 0 ≤ w := by unfold w excess; omega
    have upper : w ≤ (2:ℤ)^R := by unfold w excess; omega
    have product := mul_nonneg (sub_nonneg.mpr upper) (show 0≤(2:ℤ)^R+w by positivity)
    rw [show 2*R=R*2 by omega, pow_mul]
    change w^2 ≤ ((2:ℤ)^R)^2
    nlinarith
  have bound : (2:ℤ)^(5*j+(2*R+1)) ≤ 2^(5*j)*2^(2*R) :=
    power.trans (left.trans ((growth A x start finish).trans
      (mul_le_mul_of_nonneg_left right (by positivity))))
  rw [pow_add (2:ℤ) (5*j) (2*R+1), pow_succ (2:ℤ) (2*R)] at bound
  have positive : 0 < (2:ℤ)^(5*j) * 2^(2*R) := by positivity
  nlinarith

#print axioms reachesFixed

end CollatzConjecture.PureSignedOffsetFiniteArrival
