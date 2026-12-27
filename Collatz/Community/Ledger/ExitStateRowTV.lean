import Mathlib
import Collatz.Community.Ledger.LawWeightedFOsc

/-! Exit-state transfer and row-TV leak bound (delegate
lean-49bd52dfd152, thinking-g). Abstract finite-state algebra, no
census constants. For a substochastic kernel P with row sums r_i,
S = P + diag(1 - r) and R_i = P_i / r_i (zero-row convention
R_i = e_i = S_i): the row TV between S and R is exactly the leak
(1 - r_i)(1 - P_ii / r_i), the telescoping bound
|mu S^m f - mu R^m f| <= osc(f) * sum_{t<m} sum_i (mu S^t)_i leak_i
holds, and adjoining an absorbing exit state of value c gives the
exact identity mu P_exit^m f_exit = (mu P^m) f + (1 - sum(mu P^m)) c.
Persistence is NOT established. -/

namespace CollatzConjecture.ExitStateRowTV

open Finset
open CollatzConjecture.LawWeightedFOsc

variable {n : ℕ} [Nonempty (Fin n)]

/-- Row sum of a kernel. -/
def rowSum (P : Fin n → Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, P i j

/-- Substochastic kernel: nonnegative entries, row sums at most 1. -/
def Substochastic (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, rowSum P i ≤ 1

/-- Diagonal completion `S = P + diag(1 - r)`. -/
def diagKernel (P : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => P i j + (if j = i then 1 - rowSum P i else 0)

/-- Row-renormalised kernel `R_i = P_i / r_i`, with the explicit
zero-row convention `R_i = e_i`. -/
noncomputable def renormKernel (P : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => if rowSum P i = 0 then (if j = i then 1 else 0)
    else P i j / rowSum P i

/-- Leak term `(1 - r_i)(1 - P_ii / r_i)`, zero on a zero row. -/
noncomputable def leak (P : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  if rowSum P i = 0 then 0
  else (1 - rowSum P i) * (1 - P i i / rowSum P i)

theorem rowSum_nonneg {P : Fin n → Fin n → ℝ} (hP : Substochastic P)
    (i : Fin n) : 0 ≤ rowSum P i :=
  Finset.sum_nonneg fun j _ => hP.1 i j

theorem diag_le_rowSum {P : Fin n → Fin n → ℝ} (hP : Substochastic P)
    (i : Fin n) : P i i ≤ rowSum P i :=
  Finset.single_le_sum (fun j _ => hP.1 i j) (Finset.mem_univ i)

theorem leak_nonneg {P : Fin n → Fin n → ℝ} (hP : Substochastic P)
    (i : Fin n) : 0 ≤ leak P i := by
  unfold leak
  by_cases hr : rowSum P i = 0
  · rw [if_pos hr]
  · rw [if_neg hr]
    have hrpos : 0 < rowSum P i :=
      lt_of_le_of_ne (rowSum_nonneg hP i) (Ne.symm hr)
    exact mul_nonneg (sub_nonneg.mpr (hP.2 i))
      (sub_nonneg.mpr ((div_le_one hrpos).mpr (diag_le_rowSum hP i)))

theorem diagKernel_rowStochastic {P : Fin n → Fin n → ℝ}
    (hP : Substochastic P) : RowStochastic (diagKernel P) := by
  constructor
  · intro i j
    unfold diagKernel
    split_ifs
    · exact add_nonneg (hP.1 i j) (sub_nonneg.mpr (hP.2 i))
    · simp [hP.1 i j]
  · intro i
    unfold diagKernel
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j, (if j = i then 1 - rowSum P i else (0 : ℝ)) =
        1 - rowSum P i := by simp
    rw [h1]
    show rowSum P i + (1 - rowSum P i) = 1
    ring

theorem renormKernel_rowStochastic {P : Fin n → Fin n → ℝ}
    (hP : Substochastic P) : RowStochastic (renormKernel P) := by
  constructor
  · intro i j
    unfold renormKernel
    split_ifs with hr hj
    · norm_num
    · norm_num
    · exact div_nonneg (hP.1 i j) (rowSum_nonneg hP i)
  · intro i
    by_cases hr : rowSum P i = 0
    · simp [renormKernel, hr]
    · have hterm : (∑ k, renormKernel P i k) =
          ∑ k, P i k / rowSum P i :=
        Finset.sum_congr rfl fun k _ => by
          unfold renormKernel
          rw [if_neg hr]
      rw [hterm, ← Finset.sum_div]
      exact div_self hr

/-- (1) Row-TV identity: `TV(S_i, R_i) = leak_i`, including the
zero-row convention where both rows equal `e_i` and the leak is 0. -/
theorem tv_diag_renorm_eq_leak {P : Fin n → Fin n → ℝ}
    (hP : Substochastic P) (i : Fin n) :
    tv (diagKernel P) (renormKernel P) i = leak P i := by
  by_cases hr : rowSum P i = 0
  · have hP0 : ∀ j, P i j = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => hP.1 i j)).mp hr
      exact fun j => h j (Finset.mem_univ j)
    simp [tv, leak, diagKernel, renormKernel, hr, hP0]
  · have hrpos : 0 < rowSum P i :=
      lt_of_le_of_ne (rowSum_nonneg hP i) (Ne.symm hr)
    have hdiag : |diagKernel P i i - renormKernel P i i| =
        (1 - rowSum P i) * (1 - P i i / rowSum P i) := by
      have heq : diagKernel P i i - renormKernel P i i =
          (1 - rowSum P i) * (1 - P i i / rowSum P i) := by
        simp only [diagKernel, renormKernel, if_neg hr, if_true]
        field_simp
        ring
      rw [heq]
      exact abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hP.2 i))
        (sub_nonneg.mpr ((div_le_one hrpos).mpr (diag_le_rowSum hP i))))
    have hoff : ∀ j ∈ Finset.univ.erase i,
        |diagKernel P i j - renormKernel P i j| =
          (1 - rowSum P i) / rowSum P i * P i j := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have heq : diagKernel P i j - renormKernel P i j =
          -((1 - rowSum P i) / rowSum P i * P i j) := by
        simp only [diagKernel, renormKernel, if_neg hr, if_neg hji,
          add_zero]
        field_simp
        ring
      rw [heq, abs_neg]
      exact abs_of_nonneg (mul_nonneg
        (div_nonneg (sub_nonneg.mpr (hP.2 i)) (rowSum_nonneg hP i))
        (hP.1 i j))
    have herase : ∑ j ∈ Finset.univ.erase i, P i j =
        rowSum P i - P i i := by
      have h2 := Finset.add_sum_erase Finset.univ (P i)
        (Finset.mem_univ i)
      have h2' : P i i + ∑ j ∈ Finset.univ.erase i, P i j =
          rowSum P i := h2
      linarith [h2']
    unfold tv leak
    rw [if_neg hr]
    have hsum : ∑ j, |diagKernel P i j - renormKernel P i j| =
        |diagKernel P i i - renormKernel P i i| +
          ∑ j ∈ Finset.univ.erase i,
            |diagKernel P i j - renormKernel P i j| :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    rw [hsum, hdiag, Finset.sum_congr rfl hoff, ← Finset.mul_sum,
      herase]
    field_simp
    ring

/-- Oscillation does not increase under a row-stochastic kernel. -/
theorem osc_matVec_le {R : Fin n → Fin n → ℝ} (hR : RowStochastic R)
    (h : Fin n → ℝ) : osc (matVec R h) ≤ osc h := by
  have hsup : Finset.univ.sup'
        ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ (matVec R h) ≤
      Finset.univ.sup'
        ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h := by
    apply Finset.sup'_le
    intro i _
    calc matVec R h i = ∑ k, R i k * h k := rfl
      _ ≤ ∑ k, R i k * Finset.univ.sup'
            ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (le_sup h k) (hR.1 i k)
      _ = Finset.univ.sup'
            ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h := by
          rw [← Finset.sum_mul, hR.2 i, one_mul]
  have hinf : Finset.univ.inf'
        ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h ≤
      Finset.univ.inf'
        ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ (matVec R h) := by
    apply Finset.le_inf'
    intro i _
    calc Finset.univ.inf'
          ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h
        = ∑ k, R i k * Finset.univ.inf'
            ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h := by
          rw [← Finset.sum_mul, hR.2 i, one_mul]
      _ ≤ ∑ k, R i k * h k :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (inf_le h k) (hR.1 i k)
      _ = matVec R h i := rfl
  unfold osc
  linarith

theorem osc_rightPow_le {R : Fin n → Fin n → ℝ} (hR : RowStochastic R)
    (f : Fin n → ℝ) : ∀ j, osc (rightPow R f j) ≤ osc f := by
  intro j
  induction j with
  | zero => exact le_refl _
  | succ j ih =>
      show osc (matVec R (rightPow R f j)) ≤ osc f
      exact le_trans (osc_matVec_le hR _) ih

/-- (2) Telescoping bound:
`|mu S^m f - mu R^m f| <= osc(f) * sum_{t<m} sum_i (mu S^t)_i leak_i`. -/
theorem telescoping_bound {P : Fin n → Fin n → ℝ}
    (hP : Substochastic P) (mu : Fin n → ℝ) (hmu : IsProb mu)
    (f : Fin n → ℝ) (m : ℕ) :
    |pairing mu (rightPow (diagKernel P) f m) -
        pairing mu (rightPow (renormKernel P) f m)| ≤
      osc f * ∑ t ∈ Finset.range m,
        ∑ i, leftPow mu (diagKernel P) t i * leak P i := by
  have hS := diagKernel_rowStochastic hP
  have hR := renormKernel_rowStochastic hP
  calc |pairing mu (rightPow (diagKernel P) f m) -
          pairing mu (rightPow (renormKernel P) f m)|
      ≤ ∑ j ∈ Finset.range m,
          weight mu (diagKernel P) (renormKernel P) m j *
            osc (rightPow (renormKernel P) f j) :=
        law_weighted_centre_bound f hS hR m mu hmu
    _ ≤ ∑ j ∈ Finset.range m,
          (∑ i, leftPow mu (diagKernel P) (m - 1 - j) i * leak P i) *
            osc f := by
        apply Finset.sum_le_sum
        intro j _
        have hw : weight mu (diagKernel P) (renormKernel P) m j =
            ∑ i, leftPow mu (diagKernel P) (m - 1 - j) i * leak P i := by
          unfold weight
          apply Finset.sum_congr rfl
          intro i _
          rw [tv_diag_renorm_eq_leak hP i]
        rw [hw]
        exact mul_le_mul_of_nonneg_left (osc_rightPow_le hR f j)
          (Finset.sum_nonneg fun i _ => mul_nonneg
            ((isProb_leftPow hmu hS _).1 i) (leak_nonneg hP i))
    _ = ∑ t ∈ Finset.range m,
          (∑ i, leftPow mu (diagKernel P) t i * leak P i) * osc f :=
        Finset.sum_range_reflect
          (fun t => (∑ i, leftPow mu (diagKernel P) t i * leak P i) *
            osc f) m
    _ = osc f * ∑ t ∈ Finset.range m,
          ∑ i, leftPow mu (diagKernel P) t i * leak P i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring

/-- Left action of a kernel on a vector, over any finite type. -/
def stepVec {α : Type*} [Fintype α] (v : α → ℝ) (M : α → α → ℝ) :
    α → ℝ :=
  fun j => ∑ i, v i * M i j

/-- Iterated left action: `iterVec v M m = v M^m`. -/
def iterVec {α : Type*} [Fintype α] (v : α → ℝ) (M : α → α → ℝ) :
    ℕ → α → ℝ
  | 0 => v
  | m + 1 => stepVec (iterVec v M m) M

/-- Pairing of a vector with a function, over any finite type. -/
def dot {α : Type*} [Fintype α] (v f : α → ℝ) : ℝ := ∑ i, v i * f i

theorem iterVec_succ' {α : Type*} [Fintype α] (v : α → ℝ)
    (M : α → α → ℝ) : ∀ m, iterVec v M (m + 1) =
      iterVec (stepVec v M) M m := by
  intro m
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
      show stepVec (iterVec v M (m + 1)) M =
        stepVec (iterVec (stepVec v M) M m) M
      rw [ih]

/-- Exit kernel on `Option (Fin n)`: substochastic part plus leak
`1 - r_i` to the exit state `none`, which is absorbing. -/
def exitKernel (P : Fin n → Fin n → ℝ) :
    Option (Fin n) → Option (Fin n) → ℝ :=
  fun x y => match x, y with
    | some i, some j => P i j
    | some i, none => 1 - rowSum P i
    | none, some _ => 0
    | none, none => 1

/-- Function extended by the exit value `c`. -/
def exitFun (f : Fin n → ℝ) (c : ℝ) : Option (Fin n) → ℝ :=
  fun x => match x with
    | some i => f i
    | none => c

/-- Initial law extended by zero mass on the exit state. -/
def exitMu (mu : Fin n → ℝ) : Option (Fin n) → ℝ :=
  fun x => match x with
    | some i => mu i
    | none => 0

theorem exitKernel_row_sum (P : Fin n → Fin n → ℝ)
    (x : Option (Fin n)) : ∑ y, exitKernel P x y = 1 := by
  cases x with
  | none => simp [exitKernel, Fintype.sum_option]
  | some i =>
      rw [Fintype.sum_option]
      simp only [exitKernel]
      show (1 - rowSum P i) + rowSum P i = 1
      ring

theorem sum_stepVec {α : Type*} [Fintype α] (v : α → ℝ)
    (M : α → α → ℝ) (hM : ∀ i, ∑ j, M i j = 1) :
    ∑ j, stepVec v M j = ∑ i, v i := by
  unfold stepVec
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, hM i, mul_one]

/-- General exit invariant for an arbitrary initial vector `w` on
the adjoined state space. -/
theorem exit_invariant (P : Fin n → Fin n → ℝ) (f : Fin n → ℝ)
    (c : ℝ) : ∀ (m : ℕ) (w : Option (Fin n) → ℝ),
    dot (iterVec w (exitKernel P) m) (exitFun f c) =
      dot (iterVec (fun i => w (some i)) P m) f +
        ((∑ x, w x) -
          ∑ j, iterVec (fun i => w (some i)) P m j) * c := by
  intro m
  induction m with
  | zero =>
      intro w
      unfold dot iterVec
      rw [Fintype.sum_option, Fintype.sum_option]
      simp only [exitFun]
      ring
  | succ m ih =>
      intro w
      rw [iterVec_succ', iterVec_succ', ih (stepVec w (exitKernel P))]
      have hsome : (fun i => stepVec w (exitKernel P) (some i)) =
          stepVec (fun i => w (some i)) P := by
        funext j
        unfold stepVec
        rw [Fintype.sum_option]
        simp only [exitKernel, mul_zero, zero_add]
      have htotal : ∑ x, stepVec w (exitKernel P) x = ∑ x, w x :=
        sum_stepVec w (exitKernel P) (exitKernel_row_sum P)
      rw [hsome, htotal]

/-- (3) Exit-state exact transfer:
`mu P_exit^m f_exit = (mu P^m) f + (1 - sum(mu P^m)) c`. -/
theorem exit_transfer {P : Fin n → Fin n → ℝ} (mu : Fin n → ℝ)
    (hmu : IsProb mu) (f : Fin n → ℝ) (c : ℝ) (m : ℕ) :
    dot (iterVec (exitMu mu) (exitKernel P) m) (exitFun f c) =
      dot (iterVec mu P m) f +
        (1 - ∑ j, iterVec mu P m j) * c := by
  have h := exit_invariant P f c m (exitMu mu)
  have hsome : (fun i => exitMu mu (some i)) = mu := rfl
  have htotal : ∑ x, exitMu mu x = 1 := by
    rw [Fintype.sum_option]
    simp only [exitMu, zero_add]
    exact hmu.2
  rw [hsome, htotal] at h
  exact h

end CollatzConjecture.ExitStateRowTV
