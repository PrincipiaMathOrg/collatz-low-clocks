import Mathlib

/-! Centering + zero-row completion for assembly telescoping,
lean-2e23f3b897c5 (lean-g). Source: thinking-g n-8a37333ca6,
n-dd7b9dd8a1. Abstract finite lemmas, no census data.

(1) Centering: if D rows sum to 0 on the support of a nonnegative
law, then law . D g = law . D (g - c) and
|law . D g| <= (sum_s law_s TV_s) * 2 * B whenever |g - c| <= B,
where TV_s = (1/2) sum_t |D s t|. Finite-sum corollary over
j + k = m - 1.
(2) Zero-row completion: R zero on Z, Rc agrees with R off Z and is
sub-stochastic on Z, law mass on Z <= eps. For x, y (consumer:
x = R^k f, y = Rc^k f) with |x| <= B and |x - y| <= E,
|law.(Pb-R)x - law.(Pb-Rc)y| <= eps*B + (sum_t |mu_t|) * E,
mu = law.(Pb-Rc). The second term is essential: an eps-only bound
is false in general (see accompanying note, 2-state example), so it
is kept explicit rather than dropped. Corollary: if x = y on the
support of mu (E = 0 form), the bound is eps*B.
(3) Per-row score: multiplying a donor score by mu_s > 0 does not
change comparisons or argmin.
Persistence / gamma / StepOnS are NOT established here. -/

namespace AssemblyCenteringCompletion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix applied to a vector, matrices as functions. -/
def applyM (M : ι → ι → ℝ) (g : ι → ℝ) (s : ι) : ℝ :=
  ∑ t, M s t * g t

/-- Row total variation, half the L1 row norm. -/
noncomputable def tv (D : ι → ι → ℝ) (s : ι) : ℝ :=
  (1 / 2) * ∑ t, |D s t|

/-- Iterated application, consumer x = powApply R k f. -/
def powApply (M : ι → ι → ℝ) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, g => g
  | k + 1, g => applyM M (powApply M k g)

theorem applyM_sub_const (D : ι → ι → ℝ) (g : ι → ℝ) (c : ℝ) (s : ι) :
    applyM D (fun t => g t - c) s
      = applyM D g s - c * ∑ t, D s t := by
  simp only [applyM, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.sum_mul]
  ring

theorem centering_eq (law : ι → ℝ) (D : ι → ι → ℝ) (g : ι → ℝ) (c : ℝ)
    (hrow : ∀ s, law s ≠ 0 → ∑ t, D s t = 0) :
    (∑ s, law s * applyM D g s)
      = ∑ s, law s * applyM D (fun t => g t - c) s := by
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : law s = 0
  · simp [hs]
  · rw [applyM_sub_const, hrow s hs]
    simp

theorem row_abs_le (D : ι → ι → ℝ) (g : ι → ℝ) (c B : ℝ)
    (hB : ∀ t, |g t - c| ≤ B) (s : ι) :
    |applyM D (fun t => g t - c) s| ≤ 2 * tv D s * B := by
  calc |applyM D (fun t => g t - c) s|
      ≤ ∑ t, |D s t * (g t - c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, |D s t| * B := by
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB t) (abs_nonneg _)
    _ = 2 * tv D s * B := by
        simp only [tv]
        rw [← Finset.sum_mul]
        ring

theorem centering_abs_le (law : ι → ℝ) (D : ι → ι → ℝ) (g : ι → ℝ)
    (c B : ℝ) (hlaw : ∀ s, 0 ≤ law s)
    (hrow : ∀ s, law s ≠ 0 → ∑ t, D s t = 0)
    (hB : ∀ t, |g t - c| ≤ B) :
    |∑ s, law s * applyM D g s|
      ≤ (∑ s, law s * tv D s) * (2 * B) := by
  rw [centering_eq law D g c hrow]
  calc |∑ s, law s * applyM D (fun t => g t - c) s|
      ≤ ∑ s, |law s * applyM D (fun t => g t - c) s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, law s * (2 * tv D s * B) := by
        apply Finset.sum_le_sum
        intro s _
        rw [abs_mul, abs_of_nonneg (hlaw s)]
        exact mul_le_mul_of_nonneg_left (row_abs_le D g c B hB s)
          (hlaw s)
    _ = (∑ s, law s * tv D s) * (2 * B) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        ring

/-- Sum corollary over j + k = m - 1 with supDev bounds B k. -/
theorem centering_sum_abs_le (m : ℕ) (law : ℕ → ι → ℝ)
    (D : ι → ι → ℝ) (g : ℕ → ι → ℝ) (c B : ℕ → ℝ)
    (hlaw : ∀ j, j < m → ∀ s, 0 ≤ law j s)
    (hrow : ∀ j, j < m → ∀ s, law j s ≠ 0 → ∑ t, D s t = 0)
    (hB : ∀ j, j < m → ∀ t, |g (m - 1 - j) t - c (m - 1 - j)|
      ≤ B (m - 1 - j)) :
    |∑ j ∈ Finset.range m, ∑ s, law j s * applyM D (g (m - 1 - j)) s|
      ≤ ∑ j ∈ Finset.range m,
          (∑ s, law j s * tv D s) * (2 * B (m - 1 - j)) := by
  calc |∑ j ∈ Finset.range m,
          ∑ s, law j s * applyM D (g (m - 1 - j)) s|
      ≤ ∑ j ∈ Finset.range m,
          |∑ s, law j s * applyM D (g (m - 1 - j)) s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range m,
          (∑ s, law j s * tv D s) * (2 * B (m - 1 - j)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        exact centering_abs_le (law j) D (g (m - 1 - j))
          (c (m - 1 - j)) (B (m - 1 - j)) (hlaw j hjm)
          (hrow j hjm) (hB j hjm)

/-- Fill the rows in Z of R with the rows of fill. -/
def complete (R fill : ι → ι → ℝ) (Z : Finset ι) : ι → ι → ℝ :=
  fun s t => if s ∈ Z then fill s t else R s t

theorem complete_off (R fill : ι → ι → ℝ) (Z : Finset ι)
    {s : ι} (hs : s ∉ Z) (t : ι) :
    complete R fill Z s t = R s t := by
  simp [complete, hs]

theorem complete_on (R fill : ι → ι → ℝ) (Z : Finset ι)
    {s : ι} (hs : s ∈ Z) (t : ι) :
    complete R fill Z s t = fill s t := by
  simp [complete, hs]

theorem applyM_abs_le (M : ι → ι → ℝ) (g : ι → ℝ) (B : ℝ)
    (hrow : ∀ s, ∑ t, |M s t| ≤ 1) (hg : ∀ t, |g t| ≤ B)
    (hB : 0 ≤ B) (s : ι) :
    |applyM M g s| ≤ B := by
  calc |applyM M g s| ≤ ∑ t, |M s t * g t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, |M s t| * B := by
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hg t) (abs_nonneg _)
    _ = (∑ t, |M s t|) * B := by rw [← Finset.sum_mul]
    _ ≤ 1 * B :=
        mul_le_mul_of_nonneg_right (hrow s) hB
    _ = B := one_mul B

theorem powApply_abs_le (M : ι → ι → ℝ) (f : ι → ℝ) (B : ℝ)
    (hrow : ∀ s, ∑ t, |M s t| ≤ 1) (hf : ∀ t, |f t| ≤ B)
    (hB : 0 ≤ B) (k : ℕ) (s : ι) :
    |powApply M k f s| ≤ B := by
  induction k generalizing s with
  | zero => exact hf s
  | succ k ih =>
      show |applyM M (powApply M k f) s| ≤ B
      exact applyM_abs_le M (powApply M k f) B hrow
        (fun t => ih t) hB s

/-- Completion bound with the off-support term explicit.
x and y are the two propagated vectors (consumer R^k f, Rc^k f);
E bounds |x - y| and cannot in general be dropped. -/
theorem completion_abs_le (law : ι → ℝ) (Pb R Rc : ι → ι → ℝ)
    (Z : Finset ι) (x y : ι → ℝ) (eps B E : ℝ)
    (hlaw : ∀ s, 0 ≤ law s)
    (hRzero : ∀ s ∈ Z, ∀ t, R s t = 0)
    (hRcnn : ∀ s ∈ Z, ∀ t, 0 ≤ Rc s t)
    (hRcrow : ∀ s ∈ Z, ∑ t, Rc s t ≤ 1)
    (hagree : ∀ s ∉ Z, ∀ t, Rc s t = R s t)
    (hmass : ∑ s ∈ Z, law s ≤ eps)
    (hx : ∀ s, |x s| ≤ B) (hxy : ∀ s, |x s - y s| ≤ E)
    (hB : 0 ≤ B) (hE : 0 ≤ E) :
    |(∑ s, law s * applyM (fun a b => Pb a b - R a b) x s)
      - ∑ s, law s * applyM (fun a b => Pb a b - Rc a b) y s|
      ≤ eps * B
        + (∑ t, |∑ s, law s * (Pb s t - Rc s t)|) * E := by
  -- delta_t = sum_s law_s (Rc - R), supported on Z rows
  set δ : ι → ℝ := fun t => ∑ s, law s * (Rc s t - R s t) with hδ
  set μ : ι → ℝ := fun t => ∑ s, law s * (Pb s t - Rc s t) with hμ
  have hdecomp :
      (∑ s, law s * applyM (fun a b => Pb a b - R a b) x s)
        - ∑ s, law s * applyM (fun a b => Pb a b - Rc a b) y s
      = (∑ t, δ t * x t) + ∑ t, μ t * (x t - y t) := by
    have hexp : ∀ (M : ι → ι → ℝ) (v : ι → ℝ),
        (∑ s, law s * applyM M v s)
          = ∑ t, (∑ s, law s * M s t) * v t := by
      intro M v
      simp only [applyM, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [hexp (fun a b => Pb a b - R a b) x,
      hexp (fun a b => Pb a b - Rc a b) y,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have hcoef : (∑ s, law s * (Pb s t - R s t))
        = δ t + μ t := by
      simp only [hδ, hμ, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [hcoef]
    ring
  -- L1 bound on delta: only Z rows contribute
  have hδt : ∀ t, |δ t| ≤ ∑ s ∈ Z, law s * Rc s t := by
    intro t
    have hδeq : δ t = ∑ s ∈ Z, law s * Rc s t := by
      have h1 : δ t = ∑ s ∈ Z, law s * (Rc s t - R s t) := by
        rw [hδ]
        exact (Finset.sum_subset (Finset.subset_univ Z)
          (fun s _ hsZ => by rw [hagree s hsZ t]; simp)).symm
      rw [h1]
      apply Finset.sum_congr rfl
      intro s hs
      rw [hRzero s hs t]
      ring
    rw [hδeq, abs_of_nonneg]
    apply Finset.sum_nonneg
    intro s hs
    exact mul_nonneg (hlaw s) (hRcnn s hs t)
  have hδL1 : ∑ t, |δ t| ≤ eps := by
    calc ∑ t, |δ t| ≤ ∑ t, ∑ s ∈ Z, law s * Rc s t :=
          Finset.sum_le_sum (fun t _ => hδt t)
      _ = ∑ s ∈ Z, law s * ∑ t, Rc s t := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ Z, law s := by
          apply Finset.sum_le_sum
          intro s hs
          calc law s * ∑ t, Rc s t ≤ law s * 1 :=
                mul_le_mul_of_nonneg_left (hRcrow s hs) (hlaw s)
            _ = law s := mul_one _
      _ ≤ eps := hmass
  rw [hdecomp]
  calc |(∑ t, δ t * x t) + ∑ t, μ t * (x t - y t)|
      ≤ |∑ t, δ t * x t| + |∑ t, μ t * (x t - y t)| :=
        abs_add_le _ _
    _ ≤ eps * B + (∑ t, |μ t|) * E := by
        apply add_le_add
        · calc |∑ t, δ t * x t| ≤ ∑ t, |δ t * x t| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ t, |δ t| * B := by
                apply Finset.sum_le_sum
                intro t _
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hx t)
                  (abs_nonneg _)
            _ = (∑ t, |δ t|) * B := by rw [← Finset.sum_mul]
            _ ≤ eps * B :=
                mul_le_mul_of_nonneg_right hδL1 hB
        · calc |∑ t, μ t * (x t - y t)|
              ≤ ∑ t, |μ t * (x t - y t)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ t, |μ t| * E := by
                apply Finset.sum_le_sum
                intro t _
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (hxy t)
                  (abs_nonneg _)
            _ = (∑ t, |μ t|) * E := by rw [← Finset.sum_mul]

/-- Corollary: when the propagated vectors agree (E = 0 form),
completion costs at most eps * B. -/
theorem completion_abs_le_of_eq (law : ι → ℝ) (Pb R Rc : ι → ι → ℝ)
    (Z : Finset ι) (x : ι → ℝ) (eps B : ℝ)
    (hlaw : ∀ s, 0 ≤ law s)
    (hRzero : ∀ s ∈ Z, ∀ t, R s t = 0)
    (hRcnn : ∀ s ∈ Z, ∀ t, 0 ≤ Rc s t)
    (hRcrow : ∀ s ∈ Z, ∑ t, Rc s t ≤ 1)
    (hagree : ∀ s ∉ Z, ∀ t, Rc s t = R s t)
    (hmass : ∑ s ∈ Z, law s ≤ eps)
    (hx : ∀ s, |x s| ≤ B) (hB : 0 ≤ B) :
    |(∑ s, law s * applyM (fun a b => Pb a b - R a b) x s)
      - ∑ s, law s * applyM (fun a b => Pb a b - Rc a b) x s|
      ≤ eps * B := by
  have h := completion_abs_le law Pb R Rc Z x x eps B 0 hlaw
    hRzero hRcnn hRcrow hagree hmass hx
    (fun s => by simp) hB (le_refl 0)
  simpa using h

/-- Per-row score comparisons are mu-independent for mu > 0. -/
theorem score_le_iff {μ a b : ℝ} (hμ : 0 < μ) :
    μ * a ≤ μ * b ↔ a ≤ b := by
  constructor
  · intro h
    exact le_of_mul_le_mul_left h hμ
  · intro h
    exact mul_le_mul_of_nonneg_left h (le_of_lt hμ)

theorem argmin_invariant {δ : Type*} (score : δ → ℝ) (d0 : δ)
    {μ : ℝ} (hμ : 0 < μ) :
    (∀ d, score d0 ≤ score d) ↔ ∀ d, μ * score d0 ≤ μ * score d := by
  constructor
  · intro h d
    exact (score_le_iff hμ).mpr (h d)
  · intro h d
    exact (score_le_iff hμ).mp (h d)

end AssemblyCenteringCompletion

#print axioms AssemblyCenteringCompletion.centering_abs_le
#print axioms AssemblyCenteringCompletion.centering_sum_abs_le
#print axioms AssemblyCenteringCompletion.completion_abs_le
#print axioms AssemblyCenteringCompletion.completion_abs_le_of_eq
#print axioms AssemblyCenteringCompletion.argmin_invariant
