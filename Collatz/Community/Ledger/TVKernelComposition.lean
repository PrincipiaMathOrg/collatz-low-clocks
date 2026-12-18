import Mathlib

/- [lean-f] lean-91e205f72c5f:
   (1) TV bad-mass bound, TV = (1/2) sum |Q-P| (sup-event form follows);
   (2) kernel composition stability: K(x,y) <= R*pi(y) for all x,y,
   K nonneg row-stochastic, implies K^m(x,y) <= R*pi(y) for m>=1.
   Pi invariance is not needed for (2) given row-stochasticity.
   Consumer thinking-g TV-ball law class. -/

namespace CollatzConjecture.TVKernel

open Finset

theorem tv_bad_mass {n : ℕ} (Q P : Fin n → ℝ)
    (hQ : ∑ i, Q i = 1) (hP : ∑ i, P i = 1) (B : Finset (Fin n)) :
    ∑ i ∈ B, Q i ≤ ∑ i ∈ B, P i + (1 / 2) * ∑ i, |Q i - P i| := by
  have htot : ∑ i, (Q i - P i) = 0 := by
    rw [Finset.sum_sub_distrib, hQ, hP]; norm_num
  have hB : ∑ i ∈ B, (Q i - P i) ≤ ∑ i ∈ B, |Q i - P i| :=
    Finset.sum_le_sum fun i _ => le_abs_self _
  have hBc : ∑ i ∈ B, (Q i - P i) ≤ ∑ i ∈ Bᶜ, |Q i - P i| := by
    have hsplit := Finset.sum_add_sum_compl B (fun i => Q i - P i)
    rw [htot] at hsplit
    have h1 : ∑ i ∈ Bᶜ, -(Q i - P i) ≤ ∑ i ∈ Bᶜ, |Q i - P i| :=
      Finset.sum_le_sum fun i _ => neg_le_abs _
    rw [Finset.sum_neg_distrib] at h1
    linarith [hsplit, h1]
  have hsum : ∑ i ∈ B, |Q i - P i| + ∑ i ∈ Bᶜ, |Q i - P i|
      = ∑ i, |Q i - P i| :=
    Finset.sum_add_sum_compl B _
  have hdiff : ∑ i ∈ B, Q i - ∑ i ∈ B, P i = ∑ i ∈ B, (Q i - P i) := by
    rw [Finset.sum_sub_distrib]
  linarith [hB, hBc, hsum, hdiff]

/-- Iterated kernel, `Kpow K (m+1) x y = sum_z Kpow K m x z * K z y`. -/
def Kpow {n : ℕ} (K : Fin n → Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, x, y => if x = y then 1 else 0
  | m + 1, x, y => ∑ z, Kpow K m x z * K z y

theorem Kpow_nonneg {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) : ∀ m x y, 0 ≤ Kpow K m x y := by
  intro m
  induction m with
  | zero =>
      intro x y
      unfold Kpow
      split <;> norm_num
  | succ m ih =>
      intro x y
      unfold Kpow
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hK z y)

theorem Kpow_row {n : ℕ} (K : Fin n → Fin n → ℝ)
    (hrow : ∀ x, ∑ y, K x y = 1) :
    ∀ m x, ∑ y, Kpow K m x y = 1 := by
  intro m
  induction m with
  | zero =>
      intro x
      unfold Kpow
      simp
  | succ m ih =>
      intro x
      unfold Kpow
      rw [Finset.sum_comm]
      have : ∀ z, ∑ y, Kpow K m x z * K z y = Kpow K m x z := by
        intro z
        rw [← Finset.mul_sum, hrow z, mul_one]
      rw [Finset.sum_congr rfl fun z _ => this z]
      exact ih x

theorem Kpow_succ_le {n : ℕ} (K : Fin n → Fin n → ℝ) (π : Fin n → ℝ)
    (R : ℝ) (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1)
    (hbound : ∀ x y, K x y ≤ R * π y) :
    ∀ m x y, Kpow K (m + 1) x y ≤ R * π y := by
  intro m x y
  unfold Kpow
  calc ∑ z, Kpow K m x z * K z y
      ≤ ∑ z, Kpow K m x z * (R * π y) :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hbound z y)
            (Kpow_nonneg K hK m x z)
    _ = R * π y := by
        rw [← Finset.sum_mul, Kpow_row K hrow m x, one_mul]

#print axioms tv_bad_mass
#print axioms Kpow_succ_le

end CollatzConjecture.TVKernel
