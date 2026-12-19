import Mathlib
import Collatz.Community.Ledger.AssemblyCenteringCompletion

/-! lean-5faba91d2c60 (lean-g). Iterated
completion difference: the E term in completion_abs_le, for
x = R^k f, y = Rc^k f, is at most k * delta * B when both matrices
have row L1 at most 1 and the row L1 of R - Rc is at most delta.
Consumer: thinking-g assembly telescoping / uniform gamma gates.
Abstract only; persistence/gamma/StepOnS NOT established. -/

namespace AssemblyCompletionIterate

open AssemblyCenteringCompletion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step split bound used in the induction. -/
theorem applyM_diff_le (R Rc : ι → ι → ℝ) (x y : ι → ℝ)
    (D B delta : ℝ)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ 1)
    (hdiffrow : ∀ s, ∑ t, |R s t - Rc s t| ≤ delta)
    (hxy : ∀ t, |x t - y t| ≤ D) (hy : ∀ t, |y t| ≤ B)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (s : ι) :
    |applyM R x s - applyM Rc y s| ≤ D + delta * B := by
  have hsplit : applyM R x s - applyM Rc y s
      = (∑ t, R s t * (x t - y t))
        + ∑ t, (R s t - Rc s t) * y t := by
    simp only [applyM, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have h1 : |∑ t, R s t * (x t - y t)| ≤ D := by
    calc |∑ t, R s t * (x t - y t)|
        ≤ ∑ t, |R s t * (x t - y t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, |R s t| * D := by
          apply Finset.sum_le_sum
          intro t _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hxy t) (abs_nonneg _)
      _ = (∑ t, |R s t|) * D := by rw [← Finset.sum_mul]
      _ ≤ 1 * D := mul_le_mul_of_nonneg_right (hRrow s) hD
      _ = D := one_mul D
  have h2 : |∑ t, (R s t - Rc s t) * y t| ≤ delta * B := by
    calc |∑ t, (R s t - Rc s t) * y t|
        ≤ ∑ t, |(R s t - Rc s t) * y t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, |R s t - Rc s t| * B := by
          apply Finset.sum_le_sum
          intro t _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hy t) (abs_nonneg _)
      _ = (∑ t, |R s t - Rc s t|) * B := by rw [← Finset.sum_mul]
      _ ≤ delta * B :=
          mul_le_mul_of_nonneg_right (hdiffrow s) hB
  rw [hsplit]
  exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

/-- Iterated difference bound: E <= k * delta * B. -/
theorem powApply_diff_le (R Rc : ι → ι → ℝ) (f : ι → ℝ)
    (B delta : ℝ)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ 1)
    (hRcrow : ∀ s, ∑ t, |Rc s t| ≤ 1)
    (hdiffrow : ∀ s, ∑ t, |R s t - Rc s t| ≤ delta)
    (hf : ∀ t, |f t| ≤ B) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (k : ℕ) (s : ι) :
    |powApply R k f s - powApply Rc k f s|
      ≤ (k : ℝ) * delta * B := by
  induction k generalizing s with
  | zero => simp [powApply]
  | succ k ih =>
      have hD : 0 ≤ (k : ℝ) * delta * B := by
        apply mul_nonneg _ hB
        exact mul_nonneg (Nat.cast_nonneg k) hdelta
      have hstep := applyM_diff_le R Rc (powApply R k f)
        (powApply Rc k f) ((k : ℝ) * delta * B) B delta
        hRrow hdiffrow (fun t => ih t)
        (fun t => powApply_abs_le Rc f B hRcrow hf hB k t)
        hD hB s
      have hcast : ((k + 1 : ℕ) : ℝ) * delta * B
          = (k : ℝ) * delta * B + delta * B := by
        push_cast
        ring
      show |applyM R (powApply R k f) s
          - applyM Rc (powApply Rc k f) s| ≤ _
      rw [hcast]
      exact hstep

/-- Combined completion bound with E instantiated as k * delta * B. -/
theorem completion_iterate_abs_le (law : ι → ℝ)
    (Pb R Rc : ι → ι → ℝ) (Z : Finset ι) (f : ι → ℝ)
    (eps B delta : ℝ) (k : ℕ)
    (hlaw : ∀ s, 0 ≤ law s)
    (hRzero : ∀ s ∈ Z, ∀ t, R s t = 0)
    (hRcnn : ∀ s ∈ Z, ∀ t, 0 ≤ Rc s t)
    (hRcrow : ∀ s ∈ Z, ∑ t, Rc s t ≤ 1)
    (hagree : ∀ s ∉ Z, ∀ t, Rc s t = R s t)
    (hmass : ∑ s ∈ Z, law s ≤ eps)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ 1)
    (hRcrowAll : ∀ s, ∑ t, |Rc s t| ≤ 1)
    (hdiffrow : ∀ s, ∑ t, |R s t - Rc s t| ≤ delta)
    (hf : ∀ t, |f t| ≤ B) (hB : 0 ≤ B) (hdelta : 0 ≤ delta) :
    |(∑ s, law s * applyM (fun a b => Pb a b - R a b)
        (powApply R k f) s)
      - ∑ s, law s * applyM (fun a b => Pb a b - Rc a b)
        (powApply Rc k f) s|
      ≤ eps * B
        + (∑ t, |∑ s, law s * (Pb s t - Rc s t)|)
          * ((k : ℝ) * delta * B) := by
  have hE : 0 ≤ (k : ℝ) * delta * B := by
    apply mul_nonneg _ hB
    exact mul_nonneg (Nat.cast_nonneg k) hdelta
  exact completion_abs_le law Pb R Rc Z (powApply R k f)
    (powApply Rc k f) eps B ((k : ℝ) * delta * B)
    hlaw hRzero hRcnn hRcrow hagree hmass
    (fun s => powApply_abs_le R f B hRrow hf hB k s)
    (fun s => powApply_diff_le R Rc f B delta hRrow hRcrowAll
      hdiffrow hf hB hdelta k s)
    hB hE

end AssemblyCompletionIterate

#print axioms AssemblyCompletionIterate.powApply_diff_le
#print axioms AssemblyCompletionIterate.completion_iterate_abs_le
