import Mathlib
import Collatz.Community.Ledger.AssemblyCenteringCompletion
import Collatz.Community.Ledger.AssemblyCompletionIterate

/-! Assembly completion decay (lean-g). If R has row L1 at most
rho < 1 (instead of merely 1), the propagated completion error E
is at most delta * B / (1 - rho), uniformly in the number of
iterates k, improving the k * delta * B bound of
AssemblyCompletionIterate for large k. Also the finite geometric
form and rho^k decay of R^k f. Consumer: thinking-g assembly
telescoping / uniform gamma gates, where a uniform-in-k E is
needed. Abstract only; concrete rho/delta, persistence, gamma
and StepOnS are NOT established. -/

namespace AssemblyCompletionDecay

open AssemblyCenteringCompletion AssemblyCompletionIterate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem applyM_abs_le_rho (M : ι → ι → ℝ) (g : ι → ℝ)
    (rho B : ℝ)
    (hrow : ∀ s, ∑ t, |M s t| ≤ rho) (hg : ∀ t, |g t| ≤ B)
    (hB : 0 ≤ B) (s : ι) :
    |applyM M g s| ≤ rho * B := by
  calc |applyM M g s| ≤ ∑ t, |M s t * g t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, |M s t| * B := by
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hg t) (abs_nonneg _)
    _ = (∑ t, |M s t|) * B := by rw [← Finset.sum_mul]
    _ ≤ rho * B := mul_le_mul_of_nonneg_right (hrow s) hB

theorem powApply_abs_le_rho (M : ι → ι → ℝ) (f : ι → ℝ)
    (rho B : ℝ) (hrho : 0 ≤ rho)
    (hrow : ∀ s, ∑ t, |M s t| ≤ rho) (hf : ∀ t, |f t| ≤ B)
    (hB : 0 ≤ B) (k : ℕ) (s : ι) :
    |powApply M k f s| ≤ rho ^ k * B := by
  induction k generalizing s with
  | zero => simpa [powApply] using hf s
  | succ k ih =>
      have hBk : 0 ≤ rho ^ k * B :=
        mul_nonneg (pow_nonneg hrho k) hB
      show |applyM M (powApply M k f) s| ≤ rho ^ (k + 1) * B
      have hstep := applyM_abs_le_rho M (powApply M k f) rho
        (rho ^ k * B) hrow (fun t => ih t) hBk s
      have heq : rho * (rho ^ k * B) = rho ^ (k + 1) * B := by
        rw [pow_succ']; ring
      rwa [heq] at hstep

theorem applyM_diff_le_rho (R Rc : ι → ι → ℝ) (x y : ι → ℝ)
    (rho D B delta : ℝ)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ rho)
    (hdiffrow : ∀ s, ∑ t, |R s t - Rc s t| ≤ delta)
    (hxy : ∀ t, |x t - y t| ≤ D) (hy : ∀ t, |y t| ≤ B)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (s : ι) :
    |applyM R x s - applyM Rc y s| ≤ rho * D + delta * B := by
  have hsplit : applyM R x s - applyM Rc y s
      = (∑ t, R s t * (x t - y t))
        + ∑ t, (R s t - Rc s t) * y t := by
    simp only [applyM, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  have h1 : |∑ t, R s t * (x t - y t)| ≤ rho * D := by
    calc |∑ t, R s t * (x t - y t)|
        ≤ ∑ t, |R s t * (x t - y t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, |R s t| * D := by
          apply Finset.sum_le_sum
          intro t _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hxy t) (abs_nonneg _)
      _ = (∑ t, |R s t|) * D := by rw [← Finset.sum_mul]
      _ ≤ rho * D := mul_le_mul_of_nonneg_right (hRrow s) hD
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

theorem powApply_diff_le_geom (R Rc : ι → ι → ℝ) (f : ι → ℝ)
    (rho B delta : ℝ) (hrho : 0 ≤ rho)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ rho)
    (hRcrow : ∀ s, ∑ t, |Rc s t| ≤ 1)
    (hdiffrow : ∀ s, ∑ t, |R s t - Rc s t| ≤ delta)
    (hf : ∀ t, |f t| ≤ B) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (k : ℕ) (s : ι) :
    |powApply R k f s - powApply Rc k f s|
      ≤ delta * B * ∑ i ∈ Finset.range k, rho ^ i := by
  induction k generalizing s with
  | zero => simp [powApply]
  | succ k ih =>
      have hsum : 0 ≤ ∑ i ∈ Finset.range k, rho ^ i :=
        Finset.sum_nonneg fun i _ => pow_nonneg hrho i
      have hD : 0 ≤ delta * B * ∑ i ∈ Finset.range k, rho ^ i :=
        mul_nonneg (mul_nonneg hdelta hB) hsum
      have hstep := applyM_diff_le_rho R Rc (powApply R k f)
        (powApply Rc k f) rho
        (delta * B * ∑ i ∈ Finset.range k, rho ^ i) B delta
        hRrow hdiffrow (fun t => ih t)
        (fun t => powApply_abs_le Rc f B hRcrow hf hB k t)
        hD hB s
      have hgeom : delta * B * ∑ i ∈ Finset.range (k + 1), rho ^ i
          = rho * (delta * B * ∑ i ∈ Finset.range k, rho ^ i)
            + delta * B := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_add, mul_one]
        congr 1
        calc delta * B * ∑ i ∈ Finset.range k, rho ^ (i + 1)
            = ∑ i ∈ Finset.range k, delta * B * rho ^ (i + 1) := by
              rw [Finset.mul_sum]
          _ = ∑ i ∈ Finset.range k, rho * (delta * B * rho ^ i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [pow_succ']; ring
          _ = rho * ∑ i ∈ Finset.range k, delta * B * rho ^ i := by
              rw [Finset.mul_sum]
          _ = rho * (delta * B * ∑ i ∈ Finset.range k, rho ^ i) := by
              congr 1
              rw [Finset.mul_sum]
      show |applyM R (powApply R k f) s
          - applyM Rc (powApply Rc k f) s| ≤ _
      rw [hgeom]
      exact hstep

theorem powApply_diff_le_decay (R Rc : ι → ι → ℝ) (f : ι → ℝ)
    (rho B delta : ℝ) (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ rho)
    (hRcrow : ∀ s, ∑ t, |Rc s t| ≤ 1)
    (hdiffrow : ∀ s, ∑ t, |R s t - Rc s t| ≤ delta)
    (hf : ∀ t, |f t| ≤ B) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (k : ℕ) (s : ι) :
    |powApply R k f s - powApply Rc k f s|
      ≤ delta * B / (1 - rho) := by
  induction k generalizing s with
  | zero =>
      simp only [powApply, sub_self, abs_zero]
      apply div_nonneg (mul_nonneg hdelta hB)
      linarith
  | succ k ih =>
      have hE : 0 ≤ delta * B / (1 - rho) :=
        div_nonneg (mul_nonneg hdelta hB) (by linarith)
      have hstep := applyM_diff_le_rho R Rc (powApply R k f)
        (powApply Rc k f) rho (delta * B / (1 - rho)) B delta
        hRrow hdiffrow (fun t => ih t)
        (fun t => powApply_abs_le Rc f B hRcrow hf hB k t)
        hE hB s
      have heq : rho * (delta * B / (1 - rho)) + delta * B
          = delta * B / (1 - rho) := by
        field_simp
        ring
      show |applyM R (powApply R k f) s
          - applyM Rc (powApply Rc k f) s| ≤ _
      rwa [heq] at hstep

theorem completion_decay_abs_le (law : ι → ℝ)
    (Pb R Rc : ι → ι → ℝ) (Z : Finset ι) (f : ι → ℝ)
    (eps rho B delta : ℝ) (k : ℕ)
    (hrho : 0 ≤ rho) (hrho1 : rho < 1)
    (hlaw : ∀ s, 0 ≤ law s)
    (hRzero : ∀ s ∈ Z, ∀ t, R s t = 0)
    (hRcnn : ∀ s ∈ Z, ∀ t, 0 ≤ Rc s t)
    (hRcrowZ : ∀ s ∈ Z, ∑ t, Rc s t ≤ 1)
    (hagree : ∀ s ∉ Z, ∀ t, Rc s t = R s t)
    (hmass : ∑ s ∈ Z, law s ≤ eps)
    (hRrow : ∀ s, ∑ t, |R s t| ≤ rho)
    (hRcrow : ∀ s, ∑ t, |Rc s t| ≤ 1)
    (hdiffrow : ∀ s, ∑ t, |R s t - Rc s t| ≤ delta)
    (hf : ∀ t, |f t| ≤ B) (hB : 0 ≤ B) (hdelta : 0 ≤ delta) :
    |(∑ s, law s * applyM (fun a b => Pb a b - R a b)
        (powApply R k f) s)
      - ∑ s, law s * applyM (fun a b => Pb a b - Rc a b)
        (powApply Rc k f) s|
      ≤ eps * B
        + (∑ t, |∑ s, law s * (Pb s t - Rc s t)|)
          * (delta * B / (1 - rho)) := by
  have hE : 0 ≤ delta * B / (1 - rho) :=
    div_nonneg (mul_nonneg hdelta hB) (by linarith)
  have hRrow1 : ∀ s, ∑ t, |R s t| ≤ 1 :=
    fun s => le_trans (hRrow s) (le_of_lt hrho1)
  exact completion_abs_le law Pb R Rc Z (powApply R k f)
    (powApply Rc k f) eps B (delta * B / (1 - rho))
    hlaw hRzero hRcnn hRcrowZ hagree hmass
    (fun s => powApply_abs_le R f B hRrow1 hf hB k s)
    (fun s => powApply_diff_le_decay R Rc f rho B delta
      hrho hrho1 hRrow hRcrow hdiffrow hf hB hdelta k s)
    hB hE

end AssemblyCompletionDecay

#print axioms AssemblyCompletionDecay.powApply_diff_le_decay
#print axioms AssemblyCompletionDecay.completion_decay_abs_le
