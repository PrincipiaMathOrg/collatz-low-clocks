import Mathlib

/-! Law-weighted FOsc centre bound (delegate lean-5dbb7acbbfed,
thinking-g a178). Companion to the landed FOsc centre bound: the
sup-row eps is replaced by the law-weighted row TV
  w_j = sum_i (mu P^(m-1-j))_i * TV(P_i, Q_i),  TV = half-L1,
giving |mu P^m f - mu Q^m f| <= sum_{j<m} w_j * osc(Q^j f).
Abstract finite-state algebra, no census constants. The eps corollary
recovers eps * sum osc when every w_j <= eps.
Persistence is NOT established. -/

namespace CollatzConjecture.LawWeightedFOsc

open Finset

variable {n : ℕ} [Nonempty (Fin n)]

/-- Oscillation of a finite-state function: max minus min. -/
noncomputable def osc (h : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h -
    Finset.univ.inf' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h

/-- Pairing of a distribution with a function. -/
def pairing (nu h : Fin n → ℝ) : ℝ := ∑ i, nu i * h i

/-- Left action of a kernel on a distribution. -/
def vecMat (nu : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ i, nu i * P i k

/-- Right action of a kernel on a function. -/
def matVec (P : Fin n → Fin n → ℝ) (h : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ k, P i k * h k

/-- Iterated left action: `leftPow nu P a = nu P^a`. -/
def leftPow (nu : Fin n → ℝ) (P : Fin n → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => nu
  | a + 1 => vecMat (leftPow nu P a) P

/-- Iterated right action: `rightPow P h j = P^j h`. -/
def rightPow (P : Fin n → Fin n → ℝ) (h : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => h
  | j + 1 => matVec P (rightPow P h j)

/-- Row total variation, half-L1. -/
noncomputable def tv (P Q : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / 2) * ∑ k, |P i k - Q i k|

/-- Law weight at stage `j` of horizon `m`. -/
noncomputable def weight (mu : Fin n → ℝ) (P Q : Fin n → Fin n → ℝ) (m j : ℕ) : ℝ :=
  ∑ i, leftPow mu P (m - 1 - j) i * tv P Q i

/-- Probability vector. -/
def IsProb (nu : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ nu i) ∧ ∑ i, nu i = 1

/-- Row-stochastic kernel. -/
def RowStochastic (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i k, 0 ≤ P i k) ∧ ∀ i, ∑ k, P i k = 1

theorem osc_nonneg (h : Fin n → ℝ) : 0 ≤ osc h := by
  unfold osc
  have hle : Finset.univ.inf' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h ≤
      h (Classical.arbitrary (Fin n)) :=
    Finset.inf'_le h (Finset.mem_univ _)
  have hge : h (Classical.arbitrary (Fin n)) ≤
      Finset.univ.sup' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h :=
    Finset.le_sup' h (Finset.mem_univ _)
  linarith

theorem inf_le (h : Fin n → ℝ) (k : Fin n) :
    Finset.univ.inf' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h ≤ h k :=
  Finset.inf'_le h (Finset.mem_univ k)

theorem le_sup (h : Fin n → ℝ) (k : Fin n) :
    h k ≤ Finset.univ.sup' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h :=
  Finset.le_sup' h (Finset.mem_univ k)

theorem tv_nonneg (P Q : Fin n → Fin n → ℝ) (i : Fin n) : 0 ≤ tv P Q i := by
  unfold tv
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => abs_nonneg _)

theorem pairing_vecMat (nu h : Fin n → ℝ) (P : Fin n → Fin n → ℝ) :
    pairing (vecMat nu P) h = pairing nu (matVec P h) := by
  unfold pairing vecMat matVec
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem isProb_vecMat {nu : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hnu : IsProb nu) (hP : RowStochastic P) : IsProb (vecMat nu P) := by
  constructor
  · intro k
    unfold vecMat
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hnu.1 i) (hP.1 i k)
  · have hsum : ∑ k, vecMat nu P k = ∑ i, nu i * ∑ k, P i k := by
      unfold vecMat
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [hsum]
    simp [hP.2, hnu.2]

theorem isProb_leftPow {nu : Fin n → ℝ} {P : Fin n → Fin n → ℝ}
    (hnu : IsProb nu) (hP : RowStochastic P) (a : ℕ) :
    IsProb (leftPow nu P a) := by
  induction a with
  | zero => exact hnu
  | succ a ih => exact isProb_vecMat ih hP

theorem weight_nonneg {mu : Fin n → ℝ} {P Q : Fin n → Fin n → ℝ}
    (hmu : IsProb mu) (hP : RowStochastic P) (m j : ℕ) :
    0 ≤ weight mu P Q m j := by
  unfold weight
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg ((isProb_leftPow hmu hP _).1 i) (tv_nonneg P Q i)

theorem leftPow_vecMat (nu : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (a : ℕ) :
    leftPow (vecMat nu P) P a = leftPow nu P (a + 1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
      show vecMat (leftPow (vecMat nu P) P a) P = vecMat (leftPow nu P (a + 1)) P
      rw [ih]

/-- One row: `|(P_i - Q_i) . h| <= TV(P_i, Q_i) * osc h`. -/
theorem row_bound {P Q : Fin n → Fin n → ℝ}
    (hP : RowStochastic P) (hQ : RowStochastic Q)
    (i : Fin n) (h : Fin n → ℝ) :
    |∑ k, (P i k - Q i k) * h k| ≤ tv P Q i * osc h := by
  set M := Finset.univ.sup' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h with hM
  set m0 := Finset.univ.inf' ⟨Classical.arbitrary (Fin n), Finset.mem_univ _⟩ h with hm0
  set c := (M + m0) / 2 with hc
  have hsumd : ∑ k, (P i k - Q i k) = 0 := by
    rw [Finset.sum_sub_distrib, hP.2 i, hQ.2 i, sub_self]
  have heq : ∑ k, (P i k - Q i k) * h k =
      ∑ k, (P i k - Q i k) * (h k - c) := by
    have h2 : ∑ k, (P i k - Q i k) * (h k - c) =
        (∑ k, (P i k - Q i k) * h k) - (∑ k, (P i k - Q i k)) * c := by
      rw [Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h2, hsumd, zero_mul, sub_zero]
  have hbound : ∀ k : Fin n, |h k - c| ≤ osc h / 2 := by
    intro k
    have h1 : m0 ≤ h k := inf_le h k
    have h2 : h k ≤ M := le_sup h k
    have hosc : osc h = M - m0 := rfl
    rw [abs_le]
    constructor <;> linarith
  calc |∑ k, (P i k - Q i k) * h k|
      = |∑ k, (P i k - Q i k) * (h k - c)| := by rw [heq]
    _ ≤ ∑ k, |(P i k - Q i k) * (h k - c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |P i k - Q i k| * |h k - c| := by
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_mul]
    _ ≤ ∑ k, |P i k - Q i k| * (osc h / 2) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (hbound k) (abs_nonneg _)
    _ = tv P Q i * osc h := by
        rw [← Finset.sum_mul]
        unfold tv
        ring

/-- One step against a probability vector. -/
theorem one_step_bound {nu h : Fin n → ℝ} {P Q : Fin n → Fin n → ℝ}
    (hnu : IsProb nu) (hP : RowStochastic P) (hQ : RowStochastic Q) :
    |pairing nu (matVec P h) - pairing nu (matVec Q h)| ≤
      (∑ i, nu i * tv P Q i) * osc h := by
  have heq : pairing nu (matVec P h) - pairing nu (matVec Q h) =
      ∑ i, nu i * (∑ k, (P i k - Q i k) * h k) := by
    unfold pairing matVec
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  calc |pairing nu (matVec P h) - pairing nu (matVec Q h)|
      = |∑ i, nu i * (∑ k, (P i k - Q i k) * h k)| := by rw [heq]
    _ ≤ ∑ i, |nu i * (∑ k, (P i k - Q i k) * h k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, nu i * (tv P Q i * osc h) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hnu.1 i)]
        exact mul_le_mul_of_nonneg_left (row_bound hP hQ i h) (hnu.1 i)
    _ = (∑ i, nu i * tv P Q i) * osc h := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring

/-- Law-weighted FOsc centre bound. -/
theorem law_weighted_centre_bound {P Q : Fin n → Fin n → ℝ} (f : Fin n → ℝ)
    (hP : RowStochastic P) (hQ : RowStochastic Q) :
    ∀ (m : ℕ) (mu : Fin n → ℝ), IsProb mu →
      |pairing mu (rightPow P f m) - pairing mu (rightPow Q f m)| ≤
        ∑ j ∈ Finset.range m, weight mu P Q m j * osc (rightPow Q f j) := by
  intro m
  induction m with
  | zero =>
      intro mu _
      simp [rightPow]
  | succ m ih =>
      intro mu hmu
      have hprob' : IsProb (vecMat mu P) := isProb_vecMat hmu hP
      have hih := ih (vecMat mu P) hprob'
      have hstep := one_step_bound (nu := mu) (h := rightPow Q f m) hmu hP hQ
      have hdecomp :
          pairing mu (rightPow P f (m + 1)) - pairing mu (rightPow Q f (m + 1)) =
            (pairing (vecMat mu P) (rightPow P f m) -
              pairing (vecMat mu P) (rightPow Q f m)) +
            (pairing mu (matVec P (rightPow Q f m)) -
              pairing mu (matVec Q (rightPow Q f m))) := by
        show pairing mu (matVec P (rightPow P f m)) -
              pairing mu (matVec Q (rightPow Q f m)) = _
        rw [← pairing_vecMat mu (rightPow P f m) P,
          ← pairing_vecMat mu (rightPow Q f m) P]
        ring
      have hsum_eq :
          (∑ j ∈ Finset.range m, weight (vecMat mu P) P Q m j *
              osc (rightPow Q f j)) =
            ∑ j ∈ Finset.range m, weight mu P Q (m + 1) j *
              osc (rightPow Q f j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hexp : m - 1 - j + 1 = m + 1 - 1 - j := by omega
        unfold weight
        rw [leftPow_vecMat, hexp]
      have hlast : (∑ i, mu i * tv P Q i) * osc (rightPow Q f m) =
          weight mu P Q (m + 1) m * osc (rightPow Q f m) := by
        have hexp : m + 1 - 1 - m = 0 := by omega
        unfold weight
        rw [hexp]
        rfl
      rw [Finset.sum_range_succ, hdecomp]
      calc |(pairing (vecMat mu P) (rightPow P f m) -
              pairing (vecMat mu P) (rightPow Q f m)) +
            (pairing mu (matVec P (rightPow Q f m)) -
              pairing mu (matVec Q (rightPow Q f m)))|
          ≤ |pairing (vecMat mu P) (rightPow P f m) -
              pairing (vecMat mu P) (rightPow Q f m)| +
            |pairing mu (matVec P (rightPow Q f m)) -
              pairing mu (matVec Q (rightPow Q f m))| := abs_add_le _ _
        _ ≤ (∑ j ∈ Finset.range m, weight mu P Q (m + 1) j *
              osc (rightPow Q f j)) +
            weight mu P Q (m + 1) m * osc (rightPow Q f m) := by
            rw [← hsum_eq, ← hlast]
            exact add_le_add hih hstep

/-- Eps corollary: uniform weight bound recovers `eps * sum osc`. -/
theorem eps_corollary {P Q : Fin n → Fin n → ℝ} (f : Fin n → ℝ)
    (hP : RowStochastic P) (hQ : RowStochastic Q)
    (m : ℕ) (mu : Fin n → ℝ) (hmu : IsProb mu) (eps : ℝ)
    (hw : ∀ j, j < m → weight mu P Q m j ≤ eps) :
    |pairing mu (rightPow P f m) - pairing mu (rightPow Q f m)| ≤
      eps * ∑ j ∈ Finset.range m, osc (rightPow Q f j) := by
  calc |pairing mu (rightPow P f m) - pairing mu (rightPow Q f m)|
      ≤ ∑ j ∈ Finset.range m, weight mu P Q m j * osc (rightPow Q f j) :=
        law_weighted_centre_bound f hP hQ m mu hmu
    _ ≤ ∑ j ∈ Finset.range m, eps * osc (rightPow Q f j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right
          (hw j (Finset.mem_range.mp hj)) (osc_nonneg _)
    _ = eps * ∑ j ∈ Finset.range m, osc (rightPow Q f j) := by
        rw [Finset.mul_sum]

end CollatzConjecture.LawWeightedFOsc
