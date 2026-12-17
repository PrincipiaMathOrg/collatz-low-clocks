import Mathlib

/-! Delete-one chunk influence (delegate lean-bdd716f636be;
source thinking-g n-53d3f66299, script
audit/verify_thinking_g_chunk_influence.py).

Abstract finite algebra, no census constants: weighted
delete-one identity and contamination shift; equal-weight
delete-one deviation, average, and jackknife variance
identity; and the sharp bound that every delete-one move
squared is at most the jackknife variance, hence
Dmax^2 at most SE_jk^2 for an attained adverse maximum.
Consumer: T28 gamma readout delete-one robustness /
breakdown certificate. -/

namespace CollatzConjecture.DeleteOneInfluence

open Finset

/-- Weighted delete-one identity: with theta the weighted
mean and delete-one value (theta - w * x) / (1 - w),
theta minus the delete-one value equals
w * (x - theta) / (1 - w). Only w ≠ 1 is needed. -/
theorem weighted_delete_one {w x theta : ℝ} (hw : w ≠ 1) :
    theta - (theta - w * x) / (1 - w) =
      w * (x - theta) / (1 - w) := by
  have h1w : (1 : ℝ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  field_simp
  ring

/-- Contamination: replacing x i by x i + c (and leaving the
other values) shifts the weighted sum by exactly w i * c. -/
theorem contamination {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w x : ι → ℝ) {i : ι} (hi : i ∈ s)
    (c : ℝ) :
    (∑ j ∈ s, w j * (if j = i then x j + c else x j)) =
      (∑ j ∈ s, w j * x j) + w i * c := by
  have hterm : ∀ j ∈ s,
      w j * (if j = i then x j + c else x j) =
        w j * x j + (if j = i then w i * c else 0) := by
    intro j _
    by_cases hji : j = i
    · subst hji
      simp [mul_add]
    · simp [hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq' s i (fun _ => w i * c)]
  simp [hi]

/-- Equal-weight delete-one value: n chunks, mean theta,
chunk value xi; deleting chunk i leaves mean
(n * theta - xi) / (n - 1). -/
noncomputable def thetaDel (n : ℕ) (theta xi : ℝ) : ℝ :=
  ((n : ℝ) * theta - xi) / ((n : ℝ) - 1)

/-- Equal-weight delete-one deviation. -/
theorem thetaDel_sub {n : ℕ} (hn : (n : ℝ) ≠ 1)
    (theta xi : ℝ) :
    thetaDel n theta xi - theta =
      -(xi - theta) / ((n : ℝ) - 1) := by
  have hnm1 : ((n : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr hn
  unfold thetaDel
  field_simp
  ring

/-- Average of the delete-one values is theta, when theta
is the mean: sum of chunk values equals n * theta. -/
theorem average_thetaDel {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) {n : ℕ} (hcard : s.card = n)
    (hn : 2 ≤ n) (theta : ℝ)
    (hsum : (∑ j ∈ s, x j) = (n : ℝ) * theta) :
    (∑ j ∈ s, thetaDel n theta (x j)) / (n : ℝ) = theta := by
  have hnR : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  have hnm1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsumdel : (∑ j ∈ s, thetaDel n theta (x j)) =
      ((n : ℝ) * ((n : ℝ) * theta) -
        (∑ j ∈ s, x j)) / ((n : ℝ) - 1) := by
    have h1 : (∑ j ∈ s, thetaDel n theta (x j)) =
        (∑ j ∈ s, ((n : ℝ) * theta - x j)) / ((n : ℝ) - 1) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rfl
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, hcard]
    simp [nsmul_eq_mul]
  rw [hsumdel, hsum]
  field_simp

/-- Jackknife variance identity: (n - 1) / n times the sum
of squared delete-one deviations equals
(sum of squared chunk deviations / (n - 1)) / n. -/
theorem jackknife_variance {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) {n : ℕ} (hn : 2 ≤ n) (theta : ℝ) :
    (((n : ℝ) - 1) / (n : ℝ)) *
        (∑ j ∈ s, (thetaDel n theta (x j) - theta) ^ 2) =
      ((∑ j ∈ s, (x j - theta) ^ 2) / ((n : ℝ) - 1)) /
        (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    positivity
  have hnm1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1 : (n : ℝ) ≠ 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hterm : ∀ j ∈ s,
      (thetaDel n theta (x j) - theta) ^ 2 =
        (x j - theta) ^ 2 / ((n : ℝ) - 1) ^ 2 := by
    intro j _
    rw [thetaDel_sub hn1]
    rw [neg_div, neg_sq, div_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  field_simp

/-- SE dominates influence, per chunk: every delete-one
move squared is at most the jackknife variance
(sum of squared deviations / (n - 1)) / n, when theta is
the mean. In particular Dmax^2 ≤ SE_jk^2 for Dmax an
attained adverse delete-one move. Sharp form via
sum of deviations zero. -/
theorem delete_one_sq_le_jackknife {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    {n : ℕ} (hcard : s.card = n) (hn : 2 ≤ n)
    (theta : ℝ)
    (hsum : (∑ j ∈ s, x j) = (n : ℝ) * theta)
    {i : ι} (hi : i ∈ s) :
    (theta - thetaDel n theta (x i)) ^ 2 ≤
      ((∑ j ∈ s, (x j - theta) ^ 2) / ((n : ℝ) - 1)) /
        (n : ℝ) := by
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set d : ι → ℝ := fun j => x j - theta with hd
  have hsumd : (∑ j ∈ s, d j) = 0 := by
    have h : (∑ j ∈ s, d j) =
        (∑ j ∈ s, x j) - (n : ℝ) * theta := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard]
      simp [nsmul_eq_mul]
    rw [h, hsum, sub_self]
  have herase_sum : (∑ j ∈ s.erase i, d j) = -d i := by
    have h := Finset.add_sum_erase s d hi
    rw [hsumd] at h
    linarith
  have hcard_erase : (s.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem hi, hcard]
  -- Squares expansion on the erased index set.
  have hexpand :
      (∑ j ∈ s.erase i, (d j + d i / ((n : ℝ) - 1)) ^ 2) =
        (∑ j ∈ s.erase i, (d j) ^ 2) -
          (d i) ^ 2 / ((n : ℝ) - 1) := by
    have hterm : ∀ j ∈ s.erase i,
        (d j + d i / ((n : ℝ) - 1)) ^ 2 =
          (d j) ^ 2 + (2 * (d i / ((n : ℝ) - 1))) * d j +
            (d i / ((n : ℝ) - 1)) ^ 2 := by
      intro j _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, herase_sum,
      Finset.sum_const, hcard_erase]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h1 : (1 : ℕ) ≤ n := by omega
      rw [Nat.cast_sub h1]
      simp
    simp only [nsmul_eq_mul]
    rw [hcast]
    field_simp <;> ring
  have hnonneg :
      0 ≤ ∑ j ∈ s.erase i, (d j + d i / ((n : ℝ) - 1)) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  rw [hexpand] at hnonneg
  have herase_sq :
      (d i) ^ 2 / ((n : ℝ) - 1) ≤
        ∑ j ∈ s.erase i, (d j) ^ 2 := by linarith
  have htotal :
      (∑ j ∈ s, (d j) ^ 2) =
        (d i) ^ 2 + ∑ j ∈ s.erase i, (d j) ^ 2 := by
    exact (Finset.add_sum_erase s (fun j => (d j) ^ 2) hi).symm
  have hmove :
      (theta - thetaDel n theta (x i)) ^ 2 =
        (d i) ^ 2 / ((n : ℝ) - 1) ^ 2 := by
    have hn1 : (n : ℝ) ≠ 1 := by linarith
    have h := thetaDel_sub hn1 theta (x i)
    have h2 : theta - thetaDel n theta (x i) =
        (x i - theta) / ((n : ℝ) - 1) := by
      have hneg : theta - thetaDel n theta (x i) =
          -(thetaDel n theta (x i) - theta) := by ring
      rw [hneg, h, neg_div, neg_neg]
    rw [h2, div_pow]
  rw [hmove]
  have hsum_sq : (∑ j ∈ s, (x j - theta) ^ 2) =
      ∑ j ∈ s, (d j) ^ 2 := rfl
  rw [hsum_sq, htotal, div_div]
  have key2 : (d i) ^ 2 ≤
      (∑ j ∈ s.erase i, (d j) ^ 2) * ((n : ℝ) - 1) := by
    have key := herase_sq
    rw [div_le_iff₀ hnm1] at key
    exact key
  have hprod := mul_nonneg (le_of_lt hnm1)
    (show (0 : ℝ) ≤ (∑ j ∈ s.erase i, (d j) ^ 2) *
      ((n : ℝ) - 1) - (d i) ^ 2 by linarith)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) - 1) ^ 2),
    div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) - 1) * (n : ℝ))]
  nlinarith [hprod]

/-- Dmax form: if Dmax is an attained adverse delete-one
move theta - thetaDel at some chunk i, then
Dmax^2 ≤ jackknife variance, i.e. min delete-one value
is at least theta - SE_jk in squared form. -/
theorem dmax_sq_le_jackknife {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) {n : ℕ}
    (hcard : s.card = n) (hn : 2 ≤ n) (theta Dmax : ℝ)
    (hsum : (∑ j ∈ s, x j) = (n : ℝ) * theta)
    {i : ι} (hi : i ∈ s)
    (hD : Dmax = theta - thetaDel n theta (x i)) :
    Dmax ^ 2 ≤
      ((∑ j ∈ s, (x j - theta) ^ 2) / ((n : ℝ) - 1)) /
        (n : ℝ) := by
  rw [hD]
  exact delete_one_sq_le_jackknife s x hcard hn theta hsum hi

end CollatzConjecture.DeleteOneInfluence
