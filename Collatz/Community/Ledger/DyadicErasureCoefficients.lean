import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Bounded pushforward in normalized ℓ¹ coordinates. -/
namespace CollatzConjecture.DyadicErasure

set_option maxHeartbeats 1200000

abbrev Coefficients (α : Type*) := lp (fun _ : α => ℝ) 1

noncomputable abbrev atom {α : Type*} [DecidableEq α] (n : α) (x : ℝ) : Coefficients α :=
  lp.single (E := fun _ : α => ℝ) 1 n x

theorem norm_atom {α : Type*} [DecidableEq α] (n : α) (x : ℝ) : ‖atom n x‖=‖x‖ := by
  exact lp.norm_single (E := fun _ : α => ℝ) (p := 1) zero_lt_one n x

private theorem sum_norm {α : Type*} (x : Coefficients α) :
    Summable (fun n : α => ‖x n‖) := by
  simpa using (lp.memℓp x).summable (by simp : 0 < (1 : ENNReal).toReal)

private theorem norm_eq_sum {α : Type*} (x : Coefficients α) :
    ‖x‖=∑' n : α, ‖x n‖ := by
  simpa using lp.norm_rpow_eq_tsum (by simp : 0 < (1 : ENNReal).toReal) x

section Push
variable {α β : Type*} [DecidableEq β]
variable (f : α → β) (c : α → ℝ) {C : ℝ}

private theorem le_column (bound : ∀ n, ‖c n‖ ≤ C) (x : Coefficients α) (n : α) :
    ‖atom (f n) (c n*x n)‖ ≤ C*‖x n‖ := by
  rw [norm_atom,norm_mul]
  exact mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _)

private theorem sum_push_norm (bound : ∀ n, ‖c n‖ ≤ C) (x : Coefficients α) :
    Summable (fun n : α => ‖atom (f n) (c n*x n)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (le_column f c bound x) ((sum_norm x).mul_left C)

private theorem sum_push (bound : ∀ n, ‖c n‖ ≤ C) (x : Coefficients α) :
    Summable (fun n : α => atom (f n) (c n*x n)) :=
  Summable.of_norm (sum_push_norm f c bound x)

private noncomputable def pushLinear (bound : ∀ n, ‖c n‖ ≤ C) : Coefficients α →ₗ[ℝ] Coefficients β where
  toFun x := ∑' n : α, atom (f n) (c n*x n)
  map_add' x y := by
    change (∑' n : α, atom (f n) (c n*(x n+y n))) = _
    have pointwise (n : α) :
        atom (f n) (c n*(x n+y n))=atom (f n) (c n*x n)+atom (f n) (c n*y n) := by
      rw [mul_add]
      exact lp.single_add 1 _ _ _
    simp_rw [pointwise]
    exact (sum_push f c bound x).tsum_add (sum_push f c bound y)
  map_smul' r x := by
    change (∑' n : α, atom (f n) (c n*(r*x n))) =
      r • (∑' n : α, atom (f n) (c n*x n))
    have pointwise (n : α) :
        atom (f n) (c n*(r*x n))=r • atom (f n) (c n*x n) := by
      rw [show c n*(r*x n)=r • (c n*x n) by simp only [smul_eq_mul]; ring]
      exact lp.single_smul 1 _ _ _
    simp_rw [pointwise]
    exact (sum_push f c bound x).tsum_const_smul r

private theorem bound_pushLinear (bound : ∀ n, ‖c n‖ ≤ C) (x : Coefficients α) : ‖pushLinear f c bound x‖ ≤ C*‖x‖ := by
  change ‖∑' n : α, atom (f n) (c n*x n)‖ ≤ C*‖x‖
  calc
    _ ≤ ∑' n : α, ‖atom (f n) (c n*x n)‖ :=
      norm_tsum_le_tsum_norm (sum_push_norm f c bound x)
    _ ≤ ∑' n : α, C*‖x n‖ := (sum_push_norm f c bound x).tsum_le_tsum
      (le_column f c bound x) ((sum_norm x).mul_left C)
    _ = _ := by rw [tsum_mul_left,norm_eq_sum x]

/-- Bounded pushforward of ℓ¹ columns along an arbitrary function. -/
noncomputable def push (bound : ∀ n, ‖c n‖ ≤ C) : Coefficients α →L[ℝ] Coefficients β :=
  (pushLinear f c bound).mkContinuous C (bound_pushLinear f c bound)

theorem push_norm (bound : ∀ n, ‖c n‖ ≤ C) (nonnegative : 0 ≤ C) : ‖push f c bound‖ ≤ C :=
  (pushLinear f c bound).mkContinuous_norm_le nonnegative (bound_pushLinear f c bound)

theorem push_atom [DecidableEq α] (bound : ∀ n, ‖c n‖ ≤ C) (n : α) (a : ℝ) :
    push f c bound (atom n a)=atom (f n) (c n*a) := by
  change (∑' i : α, atom (f i) (c i*(atom n a) i)) = _
  rw [tsum_eq_single n]
  · rw [show atom n a n=a from lp.single_apply_self (E := fun _ : α => ℝ) 1 n a]
  · intro i different
    rw [show atom n a i=0 from lp.single_apply_ne (E := fun _ : α => ℝ) 1 n a different,mul_zero]
    exact lp.single_zero (E := fun _ : β => ℝ) 1 _

end Push

theorem ext_atom {α β : Type*} [DecidableEq α]
    {T V : Coefficients α →L[ℝ] Coefficients β}
    (same : ∀ n (a : ℝ), T (atom n a)=V (atom n a)) : T=V := by
  ext x : 1
  have expansion := lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) x
  calc
    T x = ∑' n : α, T (atom n (x n)) := by
      rw [←T.map_tsum expansion.summable,expansion.tsum_eq]
    _ = ∑' n : α, V (atom n (x n)) := tsum_congr (fun n => same n (x n))
    _ = V x := by rw [←V.map_tsum expansion.summable,expansion.tsum_eq]

#print axioms push_norm
#print axioms push_atom

end CollatzConjecture.DyadicErasure
