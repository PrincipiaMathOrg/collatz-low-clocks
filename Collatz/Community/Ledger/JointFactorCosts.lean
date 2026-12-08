import Mathlib

/-! Finite gcd-product amplification and signed polynomial cost bounds (audit J02). -/
namespace CollatzConjecture.JointFactorGcd

open scoped BigOperators
open Polynomial

theorem gcd_prod_dvd_prod_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ) (D : ℕ) :
    Nat.gcd D (∏ i ∈ s, f i) ∣ ∏ i ∈ s, Nat.gcd D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (gcd_mul_dvd_mul_gcd D (f a) (∏ i ∈ s, f i)).trans
      (mul_dvd_mul (dvd_refl (Nat.gcd D (f a))) ih)

theorem common_divisor_dvd_prod_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {D A : ℕ} (hAD : A ∣ D) (hAf : A ∣ ∏ i ∈ s, f i) :
    A ∣ ∏ i ∈ s, Nat.gcd D (f i) := by
  exact (Nat.dvd_gcd hAD hAf).trans (gcd_prod_dvd_prod_gcd s f D)

theorem common_divisor_le_prod_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {D A : ℕ} (hD : 0 < D) (hAD : A ∣ D) (hAf : A ∣ ∏ i ∈ s, f i) :
    A ≤ ∏ i ∈ s, Nat.gcd D (f i) := by
  classical
  have hpos : 0 < ∏ i ∈ s, Nat.gcd D (f i) :=
    Finset.prod_pos (fun i _ => Nat.gcd_pos_of_pos_left (f i) hD)
  exact Nat.le_of_dvd hpos (common_divisor_dvd_prod_gcd s f hAD hAf)

theorem common_divisor_le_prod_bound {ι : Type*} (s : Finset ι) (f B : ι → ℕ)
    {D A : ℕ} (hD : 0 < D) (hAD : A ∣ D) (hAf : A ∣ ∏ i ∈ s, f i)
    (hB : ∀ i ∈ s, Nat.gcd D (f i) ≤ B i) :
    A ≤ ∏ i ∈ s, B i := by
  exact (common_divisor_le_prod_gcd s f hD hAD hAf).trans (Finset.prod_le_prod hB)

theorem quotient_dvd_prod_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {D b : ℕ} (hb : b ∣ D) (hAf : D / b ∣ ∏ i ∈ s, f i) :
    D / b ∣ ∏ i ∈ s, Nat.gcd D (f i) := by
  exact common_divisor_dvd_prod_gcd s f (Nat.div_dvd_of_dvd hb) hAf

theorem quotient_le_prod_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {D b : ℕ} (hD : 0 < D) (hb : b ∣ D) (hAf : D / b ∣ ∏ i ∈ s, f i) :
    D / b ≤ ∏ i ∈ s, Nat.gcd D (f i) := by
  exact common_divisor_le_prod_gcd s f hD (Nat.div_dvd_of_dvd hb) hAf

/-- Transfer product divisibility without cancellation of P. -/
theorem signed_modular_product_divisibility {ι : Type*}
    (s : Finset ι) (f : ι → ℤ) {A D : ℕ} (P Q : ℤ)
    (hAD : A ∣ D) (hAQ : (A : ℤ) ∣ Q)
    (hfactor : Int.ModEq (D : ℤ) (P * Q) (∏ i ∈ s, f i)) :
    A ∣ ∏ i ∈ s, (f i).natAbs := by
  have hADZ : (A : ℤ) ∣ (D : ℤ) := Int.natCast_dvd_natCast.mpr hAD
  have hmodA : Int.ModEq (A : ℤ) (P * Q) (∏ i ∈ s, f i) :=
    Int.ModEq.of_dvd hADZ hfactor
  have hprodZ : (A : ℤ) ∣ ∏ i ∈ s, f i :=
    hmodA.dvd_iff.mp (dvd_mul_of_dvd_right hAQ P)
  have habs := Int.natCast_dvd.mp hprodZ
  simpa only [Int.natAbs_prod] using habs

/-- Evaluate the factorization modulo X^k-2 at a modular root. -/
theorem eval_binomial_factorization_modEq {ι : Type*}
    (s : Finset ι) (F : ι → ℤ[X]) (m : ι → ℕ)
    (P Q : ℤ[X]) (z : ℤ) (k D : ℕ)
    (hroot : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hfactor : X ^ k - C 2 ∣ P * Q - ∏ i ∈ s, (F i).comp (X ^ m i)) :
    Int.ModEq (D : ℤ) (P.eval z * Q.eval z)
      (∏ i ∈ s, (F i).eval (z ^ m i)) := by
  obtain ⟨H, hH⟩ := hfactor
  have heval := congrArg (fun R : ℤ[X] => R.eval z) hH
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_prod, eval_comp] at heval
  have hroot_dvd : (D : ℤ) ∣ z ^ k - 2 :=
    Int.modEq_iff_dvd.mp hroot.symm
  have hdiv : (D : ℤ) ∣ P.eval z * Q.eval z - ∏ i ∈ s, (F i).eval (z ^ m i) := by
    rw [heval]
    exact dvd_mul_of_dvd_left hroot_dvd (H.eval z)
  exact (Int.modEq_iff_dvd.mpr hdiv).symm

/-- The signed bound has no extra amplification premise. -/
theorem signed_modular_factor_bound {ι : Type*}
    (s : Finset ι) (f : ι → ℤ) {A D : ℕ} (P Q : ℤ)
    (hD : 0 < D) (hAD : A ∣ D) (hAQ : (A : ℤ) ∣ Q)
    (hfactor : Int.ModEq (D : ℤ) (P * Q) (∏ i ∈ s, f i)) :
    A ≤ ∏ i ∈ s, Nat.gcd D ((f i).natAbs) := by
  exact common_divisor_le_prod_gcd s (fun i => (f i).natAbs) hD hAD
    (signed_modular_product_divisibility s f P Q hAD hAQ hfactor)

/-- The actual polynomial premise, with the rank-polynomial divisor explicit. -/
theorem polynomial_factor_bound {ι : Type*}
    (s : Finset ι) (F : ι → ℤ[X]) (m : ι → ℕ)
    (P Q : ℤ[X]) (z : ℤ) (k : ℕ) {A D : ℕ}
    (hD : 0 < D) (hAD : A ∣ D) (hAQ : (A : ℤ) ∣ Q.eval z)
    (hroot : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hfactor : X ^ k - C 2 ∣ P * Q - ∏ i ∈ s, (F i).comp (X ^ m i)) :
    A ≤ ∏ i ∈ s, Nat.gcd D (((F i).eval (z ^ m i)).natAbs) := by
  exact signed_modular_factor_bound s (fun i => (F i).eval (z ^ m i))
    (P.eval z) (Q.eval z) hD hAD hAQ
    (eval_binomial_factorization_modEq s F m P Q z k D hroot hfactor)

theorem log_nat_product {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i ∈ s, 0 < x i) :
    Real.log ((∏ i ∈ s, x i : ℕ) : ℝ) = ∑ i ∈ s, Real.log (x i : ℝ) := by
  have hcast : ((∏ i ∈ s, x i : ℕ) : ℝ) = ∏ i ∈ s, (x i : ℝ) := by simp
  rw [hcast]
  apply Real.log_prod
  intro i hi
  exact_mod_cast (Nat.ne_of_gt (hx i hi))

theorem log_le_sum_cost_of_prod_bound {ι : Type*} (s : Finset ι)
    (x : ι → ℕ) (cost : ι → ℝ) {A : ℕ} (hA : 0 < A)
    (hx : ∀ i ∈ s, 0 < x i) (hbound : A ≤ ∏ i ∈ s, x i)
    (hcost : ∀ i ∈ s, Real.log (x i : ℝ) ≤ cost i) :
    Real.log (A : ℝ) ≤ ∑ i ∈ s, cost i := by
  calc
    Real.log (A : ℝ) ≤ Real.log ((∏ i ∈ s, x i : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hA) (by exact_mod_cast hbound)
    _ = ∑ i ∈ s, Real.log (x i : ℝ) := log_nat_product s x hx
    _ ≤ ∑ i ∈ s, cost i := Finset.sum_le_sum hcost

/-- Aggregate any explicit factorwise logarithmic estimates. -/
theorem common_divisor_log_cost {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (cost : ι → ℝ) {A D : ℕ} (hD : 0 < D) (hAD : A ∣ D)
    (hAf : A ∣ ∏ i ∈ s, f i)
    (hcost : ∀ i ∈ s, Real.log (Nat.gcd D (f i) : ℝ) ≤ cost i) :
    Real.log (A : ℝ) ≤ ∑ i ∈ s, cost i := by
  have hApos : 0 < A := by
    obtain ⟨q, hq⟩ := hAD
    by_contra! hzero
    have hAzero : A = 0 := by omega
    rw [hAzero, zero_mul] at hq
    omega
  exact log_le_sum_cost_of_prod_bound s (fun i => Nat.gcd D (f i)) cost hApos
    (fun i _ => Nat.gcd_pos_of_pos_left (f i) hD)
    (common_divisor_le_prod_gcd s f hD hAD hAf) hcost

theorem signed_modular_log_cost {ι : Type*}
    (s : Finset ι) (f : ι → ℤ) (cost : ι → ℝ) {A D : ℕ} (P Q : ℤ)
    (hD : 0 < D) (hAD : A ∣ D) (hAQ : (A : ℤ) ∣ Q)
    (hfactor : Int.ModEq (D : ℤ) (P * Q) (∏ i ∈ s, f i))
    (hcost : ∀ i ∈ s, Real.log (Nat.gcd D ((f i).natAbs) : ℝ) ≤ cost i) :
    Real.log (A : ℝ) ≤ ∑ i ∈ s, cost i := by
  exact common_divisor_log_cost s (fun i => (f i).natAbs) cost hD hAD
    (signed_modular_product_divisibility s f P Q hAD hAQ hfactor) hcost

theorem polynomial_factor_log_cost {ι : Type*}
    (s : Finset ι) (F : ι → ℤ[X]) (m : ι → ℕ) (cost : ι → ℝ)
    (P Q : ℤ[X]) (z : ℤ) (k : ℕ) {A D : ℕ}
    (hD : 0 < D) (hAD : A ∣ D) (hAQ : (A : ℤ) ∣ Q.eval z)
    (hroot : Int.ModEq (D : ℤ) (z ^ k) 2)
    (hfactor : X ^ k - C 2 ∣ P * Q - ∏ i ∈ s, (F i).comp (X ^ m i))
    (hcost : ∀ i ∈ s,
      Real.log (Nat.gcd D (((F i).eval (z ^ m i)).natAbs) : ℝ) ≤ cost i) :
    Real.log (A : ℝ) ≤ ∑ i ∈ s, cost i := by
  exact signed_modular_log_cost s (fun i => (F i).eval (z ^ m i)) cost
    (P.eval z) (Q.eval z) hD hAD hAQ
    (eval_binomial_factorization_modEq s F m P Q z k D hroot hfactor) hcost

end CollatzConjecture.JointFactorGcd
