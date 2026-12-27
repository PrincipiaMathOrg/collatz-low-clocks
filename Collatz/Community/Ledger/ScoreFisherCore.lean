import Mathlib

/- Score / Fisher / observed-information identities: finite abstract core.
Staged slice of lean-14af2aed718d. The concrete tilt family, its score
function, J_o affinity and the martingale property in the StepOnS target
law are NOT established here; the tilt normalization identity
`∑ i, p i * s i = 0` is an explicit hypothesis. This file proves the
finite identities that follow from it: Fisher information is the
p-variance of the score, is nonnegative, vanishes iff the score is
p-a.e. zero, and bounds every p-covariance with the score
(Cauchy-Schwarz / affinity bound). Collatz is not proved; neither open
step is discharged. -/

namespace CollatzConjecture.ScoreFisherCore

open Finset

variable {ι : Type*} [Fintype ι] {p s : ι → ℝ}

/-- Fisher information of a finite score `s` under weights `p`. -/
def fisher (p s : ι → ℝ) : ℝ := ∑ i, p i * s i ^ 2

theorem fisher_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ fisher p s :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

/-- Observed-information / variance identity: with mean score `μ`,
Fisher information minus `μ^2` is the centred second moment. -/
theorem fisher_sub_mean_sq (hp1 : ∑ i, p i = 1) :
    fisher p s - (∑ i, p i * s i) ^ 2 =
      ∑ i, p i * (s i - ∑ j, p j * s j) ^ 2 := by
  set μ := ∑ j, p j * s j with hμ
  have e : (∑ i, p i * (s i - μ) ^ 2) =
      ∑ i, (p i * s i ^ 2 - 2 * μ * (p i * s i) + μ ^ 2 * p i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp1]
  simp [fisher]
  ring

/-- Under the tilt normalization identity (mean score zero), Fisher
information equals the centred second moment exactly. -/
theorem fisher_eq_centred (hp1 : ∑ i, p i = 1)
    (hmean : ∑ i, p i * s i = 0) :
    fisher p s = ∑ i, p i * (s i - ∑ j, p j * s j) ^ 2 := by
  have h := fisher_sub_mean_sq (p := p) (s := s) hp1
  rw [hmean] at h
  rw [hmean]
  linarith

/-- Fisher information vanishes iff every positively weighted score
value is zero. -/
theorem fisher_eq_zero_iff (hp : ∀ i, 0 ≤ p i) :
    fisher p s = 0 ↔ ∀ i, p i ≠ 0 → s i = 0 := by
  constructor
  · intro h i hpi
    have hterm : p i * s i ^ 2 = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hp j) (sq_nonneg _))).mp h i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm with hp0 | hs0
    · exact absurd hp0 hpi
    · exact pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp hs0
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    by_cases hpi : p i = 0
    · rw [hpi, zero_mul]
    · rw [h i hpi]; simp

/-- Affinity / covariance bound: for any observable `a`,
`(∑ p i * s i * a i)^2 ≤ fisher p s * ∑ p i * a i ^ 2`.
This is the finite Cauchy-Schwarz step behind score-affinity
estimates; the concrete affinity identification remains an interface. -/
theorem score_cov_sq_le (hp : ∀ i, 0 ≤ p i) (a : ι → ℝ) :
    (∑ i, p i * s i * a i) ^ 2 ≤
      fisher p s * ∑ i, p i * a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i) * s i) (fun i => Real.sqrt (p i) * a i)
  have hsqrt : ∀ i, Real.sqrt (p i) ^ 2 = p i :=
    fun i => Real.sq_sqrt (hp i)
  simp only [mul_pow, hsqrt] at h
  have e1 : (∑ i, Real.sqrt (p i) * s i * (Real.sqrt (p i) * a i)) =
      ∑ i, p i * s i * a i := by
    apply Finset.sum_congr rfl
    intro i _
    have : Real.sqrt (p i) * Real.sqrt (p i) = p i :=
      Real.mul_self_sqrt (hp i)
    calc Real.sqrt (p i) * s i * (Real.sqrt (p i) * a i)
        = (Real.sqrt (p i) * Real.sqrt (p i)) * (s i * a i) := by ring
      _ = p i * s i * a i := by rw [this]; ring
  rw [e1] at h
  exact h

/-- Martingale-difference orthogonality, finite form: if the score has
mean zero under `p` and `a` is constant on the support in the sense
`a i = c` whenever `p i ≠ 0`, then the score-observable covariance
vanishes. The concrete conditional-expectation tower is an interface. -/
theorem score_cov_const_eq_zero (hmean : ∑ i, p i * s i = 0)
    {a : ι → ℝ} {c : ℝ} (ha : ∀ i, p i ≠ 0 → a i = c) :
    ∑ i, p i * s i * a i = 0 := by
  have e : (∑ i, p i * s i * a i) = c * ∑ i, p i * s i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hpi : p i = 0
    · simp [hpi]
    · rw [ha i hpi]; ring
  rw [e, hmean, mul_zero]

end CollatzConjecture.ScoreFisherCore
