import Mathlib

namespace CollatzConjecture.OccupancyPerturbation

/- Abstract conditional core for lean-6cd020a5e334
(occupancy-weighted perturbation + stationary bound).

`P P'` are finite stochastic matrices (row sums `1`, entries
nonnegative), `mu muprime pi piprime` probability vectors, and
`delta` a Dobrushin contraction coefficient in hypothesis form:
every zero-sum vector contracts by `delta s` after `s` steps of
`P`.  Persistence, the census identification of `P`, and the
numeric `q = 20` coefficients are explicit unproved links;
nothing here states necessity or an iff.  Proved exactly:
(1) fixed-`mu` occupancy-weighted perturbation bound;
(2) joint initial-law + occupancy bound;
(3) stationary-distribution bound when `delta q < 1`. -/

open Finset

variable {n : ℕ}

/-- The `ℓ¹` norm of a finite vector. -/
def l1 (v : Fin n → ℝ) : ℝ := ∑ i, |v i|

/-- Row `i` `ℓ¹` distance between `P'` and `P`. -/
def rowL1 (P P' : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, |P' i j - P i j|

/-- One row-vector step: `step P v = v ᵥ* P`. -/
def step (P : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i, v i * P i j

/-- `q` row-vector steps. -/
def iter (P : Fin n → Fin n → ℝ) (q : ℕ) (v : Fin n → ℝ) : Fin n → ℝ :=
  (step P)^[q] v

theorem iter_zero (P : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    iter P 0 v = v := rfl

theorem iter_succ (P : Fin n → Fin n → ℝ) (q : ℕ) (v : Fin n → ℝ) :
    iter P (q + 1) v = step P (iter P q v) := by
  simp [iter, Function.iterate_succ_apply']

theorem l1_nonneg (v : Fin n → ℝ) : 0 ≤ l1 v :=
  Finset.sum_nonneg fun i _ => abs_nonneg _

theorem l1_add_le (v w : Fin n → ℝ) : l1 (v + w) ≤ l1 v + l1 w := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

theorem l1_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Fin n → ℝ) :
    l1 (∑ t ∈ s, f t) ≤ ∑ t ∈ s, l1 (f t) := by
  induction s using Finset.induction with
  | empty => simp [l1]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h := l1_add_le (f a) (∑ t ∈ s, f t)
      linarith

theorem step_add (P : Fin n → Fin n → ℝ) (v w : Fin n → ℝ) :
    step P (v + w) = step P v + step P w := by
  funext j
  simp [step, add_mul, Finset.sum_add_distrib]

theorem step_sub (P : Fin n → Fin n → ℝ) (v w : Fin n → ℝ) :
    step P (v - w) = step P v - step P w := by
  funext j
  simp [step, sub_mul, Finset.sum_sub_distrib]

theorem iter_sub (P : Fin n → Fin n → ℝ) (q : ℕ) (v w : Fin n → ℝ) :
    iter P q (v - w) = iter P q v - iter P q w := by
  induction q with
  | zero => rfl
  | succ q ih => rw [iter_succ, iter_succ, iter_succ, ih, step_sub]

theorem step_sum {ι : Type*} (P : Fin n → Fin n → ℝ) (s : Finset ι)
    (f : ι → Fin n → ℝ) :
    step P (∑ t ∈ s, f t) = ∑ t ∈ s, step P (f t) := by
  funext j
  unfold step
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem sum_step (P : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (v : Fin n → ℝ) :
    ∑ j, step P v j = ∑ i, v i := by
  unfold step
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, hrow i, mul_one]

theorem step_nonneg (P : Fin n → Fin n → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) (j : Fin n) :
    0 ≤ step P v j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hP i j)

theorem iter_nonneg (P : Fin n → Fin n → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) {v : Fin n → ℝ}
    (hv : ∀ i, 0 ≤ v i) (q : ℕ) (j : Fin n) :
    0 ≤ iter P q v j := by
  induction q generalizing v j with
  | zero => exact hv j
  | succ q ih =>
      rw [iter_succ]
      exact step_nonneg P hP (fun i => ih hv i) j

theorem iter_stationary (P : Fin n → Fin n → ℝ) {v : Fin n → ℝ}
    (hv : step P v = v) (q : ℕ) :
    iter P q v = v := by
  induction q with
  | zero => rfl
  | succ q ih => rw [iter_succ, ih, hv]

theorem sum_step_sub (P P' : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1)
    (hrow' : ∀ i, ∑ j, P' i j = 1) (a : Fin n → ℝ) :
    ∑ j, (step P' a - step P a) j = 0 := by
  simp only [Pi.sub_apply]
  rw [Finset.sum_sub_distrib, sum_step P' hrow', sum_step P hrow,
    sub_self]

theorem l1_step_sub_le (P P' : Fin n → Fin n → ℝ) (a : Fin n → ℝ) :
    l1 (step P' a - step P a) ≤ ∑ i, |a i| * rowL1 P P' i := by
  have hpoint : ∀ j, (step P' a - step P a) j
      = ∑ i, a i * (P' i j - P i j) := by
    intro j
    simp [step, mul_sub, Finset.sum_sub_distrib]
  calc l1 (step P' a - step P a)
      = ∑ j, |∑ i, a i * (P' i j - P i j)| := by
        unfold l1
        exact Finset.sum_congr rfl fun j _ => by rw [hpoint j]
    _ ≤ ∑ j, ∑ i, |a i| * |P' i j - P i j| := by
        apply Finset.sum_le_sum
        intro j _
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        exact Finset.sum_le_sum fun i _ => by rw [abs_mul]
    _ = ∑ i, |a i| * rowL1 P P' i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        unfold rowL1
        rw [Finset.mul_sum]

/-- Telescoping identity behind the occupancy bound. -/
theorem iter_sub_eq_sum (P P' : Fin n → Fin n → ℝ)
    (mu : Fin n → ℝ) (q : ℕ) :
    iter P' q mu - iter P q mu
      = ∑ t ∈ Finset.range q,
          iter P (q - 1 - t)
            (step P' (iter P' t mu) - step P (iter P' t mu)) := by
  induction q with
  | zero => simp [iter_zero]
  | succ q ih =>
      have hdecomp :
          iter P' (q + 1) mu - iter P (q + 1) mu
            = step P (iter P' q mu - iter P q mu)
              + (step P' (iter P' q mu) - step P (iter P' q mu)) := by
        rw [iter_succ, iter_succ, step_sub]
        abel
      rw [hdecomp, ih, step_sum, Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_range] at ht
        have hexp : q + 1 - 1 - t = (q - 1 - t) + 1 := by omega
        rw [hexp, iter_succ]
      · simp [iter_zero]

/-- (1) Fixed-`mu` occupancy-weighted perturbation bound. -/
theorem occupancy_bound (P P' : Fin n → Fin n → ℝ)
    (hPnn : ∀ i j, 0 ≤ P i j) (hP'nn : ∀ i j, 0 ≤ P' i j)
    (hProw : ∀ i, ∑ j, P i j = 1) (hP'row : ∀ i, ∑ j, P' i j = 1)
    (delta : ℕ → ℝ) (hdelta_nn : ∀ s, 0 ≤ delta s)
    (hcontract : ∀ (s : ℕ) (v : Fin n → ℝ),
      ∑ i, v i = 0 → l1 (iter P s v) ≤ delta s * l1 v)
    (mu : Fin n → ℝ) (hmu_nn : ∀ i, 0 ≤ mu i) (q : ℕ) :
    l1 (iter P' q mu - iter P q mu)
      ≤ ∑ t ∈ Finset.range q,
          (∑ i, iter P' t mu i * rowL1 P P' i) * delta (q - 1 - t) := by
  rw [iter_sub_eq_sum]
  refine le_trans (l1_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro t _
  have ha_nn : ∀ i, 0 ≤ iter P' t mu i :=
    fun i => iter_nonneg P' hP'nn hmu_nn t i
  have hstep : l1 (step P' (iter P' t mu) - step P (iter P' t mu))
      ≤ ∑ i, iter P' t mu i * rowL1 P P' i := by
    refine le_trans (l1_step_sub_le P P' _) ?_
    apply Finset.sum_le_sum
    intro i _
    rw [abs_of_nonneg (ha_nn i)]
  calc l1 (iter P (q - 1 - t)
          (step P' (iter P' t mu) - step P (iter P' t mu)))
      ≤ delta (q - 1 - t)
          * l1 (step P' (iter P' t mu) - step P (iter P' t mu)) :=
        hcontract _ _ (sum_step_sub P P' hProw hP'row _)
    _ ≤ delta (q - 1 - t)
          * ∑ i, iter P' t mu i * rowL1 P P' i :=
        mul_le_mul_of_nonneg_left hstep (hdelta_nn _)
    _ = (∑ i, iter P' t mu i * rowL1 P P' i) * delta (q - 1 - t) :=
        mul_comm _ _

/-- (2) Joint initial-law + occupancy bound. -/
theorem joint_bound (P P' : Fin n → Fin n → ℝ)
    (hPnn : ∀ i j, 0 ≤ P i j) (hP'nn : ∀ i j, 0 ≤ P' i j)
    (hProw : ∀ i, ∑ j, P i j = 1) (hP'row : ∀ i, ∑ j, P' i j = 1)
    (delta : ℕ → ℝ) (hdelta_nn : ∀ s, 0 ≤ delta s)
    (hcontract : ∀ (s : ℕ) (v : Fin n → ℝ),
      ∑ i, v i = 0 → l1 (iter P s v) ≤ delta s * l1 v)
    (mu muprime : Fin n → ℝ)
    (hmu_nn : ∀ i, 0 ≤ mu i) (hmuprime_nn : ∀ i, 0 ≤ muprime i)
    (hmu_sum : ∑ i, mu i = 1) (hmuprime_sum : ∑ i, muprime i = 1)
    (q : ℕ) :
    l1 (iter P' q muprime - iter P q mu)
      ≤ delta q * l1 (muprime - mu)
        + ∑ t ∈ Finset.range q,
            (∑ i, iter P' t muprime i * rowL1 P P' i)
              * delta (q - 1 - t) := by
  have hdecomp :
      iter P' q muprime - iter P q mu
        = (iter P' q muprime - iter P q muprime)
          + iter P q (muprime - mu) := by
    rw [iter_sub]
    abel
  have hzero : ∑ i, (muprime - mu) i = 0 := by
    simp only [Pi.sub_apply]
    rw [Finset.sum_sub_distrib, hmuprime_sum, hmu_sum, sub_self]
  calc l1 (iter P' q muprime - iter P q mu)
      ≤ l1 (iter P' q muprime - iter P q muprime)
          + l1 (iter P q (muprime - mu)) := by
        rw [hdecomp]
        exact l1_add_le _ _
    _ ≤ (∑ t ∈ Finset.range q,
            (∑ i, iter P' t muprime i * rowL1 P P' i)
              * delta (q - 1 - t))
          + delta q * l1 (muprime - mu) :=
        add_le_add
          (occupancy_bound P P' hPnn hP'nn hProw hP'row delta
            hdelta_nn hcontract muprime hmuprime_nn q)
          (hcontract q _ hzero)
    _ = delta q * l1 (muprime - mu)
          + ∑ t ∈ Finset.range q,
              (∑ i, iter P' t muprime i * rowL1 P P' i)
                * delta (q - 1 - t) := by ring

/-- (3) Stationary-distribution bound when `delta q < 1`. -/
theorem stationary_bound (P P' : Fin n → Fin n → ℝ)
    (hPnn : ∀ i j, 0 ≤ P i j) (hP'nn : ∀ i j, 0 ≤ P' i j)
    (hProw : ∀ i, ∑ j, P i j = 1) (hP'row : ∀ i, ∑ j, P' i j = 1)
    (delta : ℕ → ℝ) (hdelta_nn : ∀ s, 0 ≤ delta s)
    (hcontract : ∀ (s : ℕ) (v : Fin n → ℝ),
      ∑ i, v i = 0 → l1 (iter P s v) ≤ delta s * l1 v)
    (pi piprime : Fin n → ℝ)
    (hpi_nn : ∀ i, 0 ≤ pi i) (hpiprime_nn : ∀ i, 0 ≤ piprime i)
    (hpi_sum : ∑ i, pi i = 1) (hpiprime_sum : ∑ i, piprime i = 1)
    (hpi_stat : step P pi = pi) (hpiprime_stat : step P' piprime = piprime)
    (q : ℕ) (hdelta_lt : delta q < 1) :
    l1 (piprime - pi)
      ≤ (∑ i, piprime i * rowL1 P P' i)
          * (∑ s ∈ Finset.range q, delta s) / (1 - delta q) := by
  have hjoint := joint_bound P P' hPnn hP'nn hProw hP'row delta
    hdelta_nn hcontract pi piprime hpi_nn hpiprime_nn hpi_sum
    hpiprime_sum q
  rw [iter_stationary P' hpiprime_stat q,
    iter_stationary P hpi_stat q] at hjoint
  have hsum :
      (∑ t ∈ Finset.range q,
          (∑ i, iter P' t piprime i * rowL1 P P' i) * delta (q - 1 - t))
        = (∑ i, piprime i * rowL1 P P' i)
            * ∑ s ∈ Finset.range q, delta s := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect
      (fun s => (∑ i, piprime i * rowL1 P P' i) * delta s) q]
    apply Finset.sum_congr rfl
    intro t _
    rw [iter_stationary P' hpiprime_stat t]
  rw [hsum] at hjoint
  have hpos : 0 < 1 - delta q := sub_pos.mpr hdelta_lt
  rw [le_div_iff₀ hpos]
  linarith

end CollatzConjecture.OccupancyPerturbation
