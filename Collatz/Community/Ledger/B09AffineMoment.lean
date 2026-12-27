import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.B09AffineMoment
open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


noncomputable def rho : ℝ := (1+Real.sqrt 3)/Real.sqrt 2

theorem square : rho^2 = 2 + Real.sqrt 3 := by
  unfold rho
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem lower : (3:ℝ)/2 ≤ rho := by
  have p : 0<rho := by unfold rho;positivity
  have s : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  nlinarith [square]

theorem gain : rho^20 < 2^19 := by
  have t : Real.sqrt 3 ≤ (17321:ℝ)/10000 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [show 20=2*10 by decide,pow_mul,square]
  calc
    _ ≤ (2+(17321:ℝ)/10000)^10 := by gcongr
    _ < _ := by norm_num

theorem short (k : ℕ) : (k:ℝ) ≤ rho^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    by_cases l : 2 ≤ k
    · have g : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast l
      nlinarith [lower]
    interval_cases k <;> norm_num <;> nlinarith [lower]

/-- Every odd affine progression has the complete-block moment. -/
theorem affine (a b k : ℕ) (odd : b%2=1) (x : ℝ) :
    (∑ i ∈ range (2^k), x^shortcutOddCount k (a+b*i)) = (1+x)^k := by
  let f (i : Fin (2^k)) : Fin (2^k) :=
    ⟨(a+b*(i:ℕ))%2^k,Nat.mod_lt _ (by positivity)⟩
  have hi : Injective f := by
    intro i j e
    have h : Nat.ModEq (2^k) (a+b*(i:ℕ)) (a+b*(j:ℕ)) := congrArg Fin.val e
    have s : Nat.Coprime (2^k) b := by
      have g : Nat.Coprime 2 b := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)
      exact g.pow_left _
    have q := (Nat.ModEq.add_left_cancel' a h).cancel_left_of_coprime s
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using q)
  let E := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hi)
  have t : (∑ i : Fin (2^k), x^shortcutOddCount k ((a+b*(i:ℕ))%2^k)) =
      ∑ i : Fin (2^k), x^shortcutOddCount k (i:ℕ) :=
    Equiv.sum_comp E (fun i : Fin (2^k) => x^shortcutOddCount k (i:ℕ))
  simp only [shortcutOddCount_mod_pow] at t
  rw [←Fin.sum_univ_eq_sum_range (fun i => x^shortcutOddCount k (a+b*i)),t,
      Fin.sum_univ_eq_sum_range (fun i => x^shortcutOddCount k i)]
  simpa using sum_shortcutOddCount_pow_dyadic x k 1

#print axioms square
#print axioms lower
#print axioms gain
#print axioms short
#print axioms affine
end CollatzConjecture.B09AffineMoment
