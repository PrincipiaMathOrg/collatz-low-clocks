import Mathlib

/-!
Identity bound + split-scale finite laws
(lean-ee771bd831d5, LTtheta aggregate lower tail).

Abstract finite-law form with explicit hypotheses: a law is a
nonnegative mass function `p` on a finite type with total mass
one, `f` is a positive density factor, and the reciprocal
moment bound `∑ i, p i / f i ≤ 1` is an explicit hypothesis
(it is the identity `E_p[1/f] = 1` when `f` is a density ratio
against `p`).  Total-variation bounds enter the split-scale
statement as explicit hypotheses on event masses.  Identification
of `p, f` with the cascade laws `p_s, p_d` and `f_d = Q p_d`
on `Z/3^O` is the consumer's hypothesis, not asserted here.
No Collatz claim.
-/

namespace IdentityBoundSplitScale

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Identity (Markov) bound: `P_p(f ≤ ε) ≤ ε` whenever the
reciprocal moment `E_p[1/f] ≤ 1`. -/
theorem prob_le_of_reciprocal_le {p f : ι → ℝ} {ε : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 < f i)
    (hrec : ∑ i, p i / f i ≤ 1) (hε : 0 ≤ ε) :
    ∑ i ∈ Finset.univ.filter (fun i => f i ≤ ε), p i ≤ ε := by
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => f i ≤ ε),
      p i ≤ ε * (p i / f i) := by
    intro i hi
    have hfi : f i ≤ ε := (Finset.mem_filter.mp hi).2
    have hnn : 0 ≤ p i / f i := div_nonneg (hp i) (hf i).le
    have h : f i * (p i / f i) ≤ ε * (p i / f i) :=
      mul_le_mul_of_nonneg_right hfi hnn
    rwa [mul_div_cancel₀ _ (hf i).ne'] at h
  calc ∑ i ∈ Finset.univ.filter (fun i => f i ≤ ε), p i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => f i ≤ ε), ε * (p i / f i) :=
        Finset.sum_le_sum hterm
    _ = ε * ∑ i ∈ Finset.univ.filter (fun i => f i ≤ ε), p i / f i := by
        rw [Finset.mul_sum]
    _ ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left
          (le_trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => div_nonneg (hp i) (hf i).le)) hrec) hε
    _ = ε := mul_one ε

/-- Fractional reciprocal moment: `E_p[f^(-t)] ≤ 1` for
`t ∈ [0,1]` whenever `E_p[1/f] ≤ 1`, by weighted AM-GM
`(1/f)^t ≤ t/f + (1-t)` pointwise. -/
theorem rpow_moment_le_one {p f : ι → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 < f i)
    (hsum : ∑ i, p i = 1) (hrec : ∑ i, p i / f i ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ i, p i * (f i) ^ (-t) ≤ 1 := by
  have hpoint : ∀ i, (f i) ^ (-t) ≤ t * (1 / f i) + (1 - t) := by
    intro i
    have h1 : (f i) ^ (-t) = (1 / f i) ^ t := by
      rw [Real.rpow_neg (hf i).le, ← Real.inv_rpow (hf i).le, one_div]
    rw [h1]
    have h := Real.geom_mean_le_arith_mean2_weighted ht0
      (sub_nonneg.mpr ht1) (one_div_nonneg.mpr (hf i).le)
      (by norm_num : (0:ℝ) ≤ 1) (by ring : t + (1 - t) = 1)
    simpa using h
  calc ∑ i, p i * (f i) ^ (-t)
      ≤ ∑ i, p i * (t * (1 / f i) + (1 - t)) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hpoint i) (hp i)
    _ = ∑ i, (t * (p i / f i) + (1 - t) * p i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [div_eq_mul_inv]
        ring
    _ = t * (∑ i, p i / f i) + (1 - t) * (∑ i, p i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ t * 1 + (1 - t) * 1 := by
        rw [hsum]
        exact add_le_add (mul_le_mul_of_nonneg_left hrec ht0) le_rfl
    _ = 1 := by ring

/-- Gap: a ratio `λ/μ` with `λ` a natural and `μ > 0` is
either `0` or at least `1/μ`. -/
theorem gap {μ : ℝ} (hμ : 0 < μ) (lam : ℕ) :
    (lam : ℝ) / μ = 0 ∨ 1 / μ ≤ (lam : ℝ) / μ := by
  rcases Nat.eq_zero_or_pos lam with h | h
  · left
    simp [h]
  · right
    have h1 : (1:ℝ) ≤ (lam : ℝ) := by exact_mod_cast h
    gcongr

/-- Split-scale factorisation: if `G = fa * h` and
`G ≤ μ^(-θ)` then one factor is at most `μ^(-θ/2)`. -/
theorem factor_le_of_mul_le {μ θ fa h : ℝ} (hμ : 0 < μ)
    (hfa : 0 ≤ fa) (hh : 0 ≤ h)
    (hG : fa * h ≤ μ ^ (-θ)) :
    fa ≤ μ ^ (-θ / 2) ∨ h ≤ μ ^ (-θ / 2) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hpos : 0 < μ ^ (-θ / 2) := Real.rpow_pos_of_pos hμ _
  have hmul : μ ^ (-θ / 2) * μ ^ (-θ / 2) < fa * h :=
    mul_lt_mul'' h1 h2 hpos.le hpos.le
  have hsq : μ ^ (-θ / 2) * μ ^ (-θ / 2) = μ ^ (-θ) := by
    rw [← Real.rpow_add hμ]
    ring_nf
  rw [hsq] at hmul
  exact absurd hG (not_le.mpr hmul)

/-- Finite union bound for event masses. -/
theorem sum_union_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (A B : Finset ι) :
    ∑ i ∈ A ∪ B, p i ≤ (∑ i ∈ A, p i) + ∑ i ∈ B, p i := by
  have hdisj : Disjoint A (B \ A) := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    exact (Finset.mem_sdiff.mp hiB).2 hiA
  have hunion : A ∪ B = A ∪ (B \ A) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hunion, Finset.sum_union hdisj]
  have hle : ∑ i ∈ B \ A, p i ≤ ∑ i ∈ B, p i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun i _ _ => hp i)
  linarith

/-- Split-scale (LTtheta) assembly: if the lower-tail event
`E` is covered by three events whose masses are at most
`a`, `u`, `v` respectively (the first from the identity bound
at scale `θ/2`, the other two the total-variation errors),
then `P_p(E) ≤ a + u + v`. -/
theorem split_scale {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {E A B C : Finset ι} {a u v : ℝ}
    (hcover : E ⊆ A ∪ B ∪ C)
    (hA : ∑ i ∈ A, p i ≤ a) (hB : ∑ i ∈ B, p i ≤ u)
    (hC : ∑ i ∈ C, p i ≤ v) :
    ∑ i ∈ E, p i ≤ a + u + v := by
  calc ∑ i ∈ E, p i ≤ ∑ i ∈ A ∪ B ∪ C, p i :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover
          (fun i _ _ => hp i)
    _ ≤ (∑ i ∈ A ∪ B, p i) + ∑ i ∈ C, p i := sum_union_le hp _ _
    _ ≤ ((∑ i ∈ A, p i) + ∑ i ∈ B, p i) + ∑ i ∈ C, p i := by
        have hle := sum_union_le hp A B
        linarith
    _ ≤ a + u + v := by linarith

/-- Total-variation transfer: an event bound under one law
transfers to another law at the cost of the TV error. -/
theorem tv_transfer {p q : ι → ℝ} {E : Finset ι} {a u : ℝ}
    (hq : ∑ i ∈ E, q i ≤ a)
    (htv : |(∑ i ∈ E, p i) - ∑ i ∈ E, q i| ≤ u) :
    ∑ i ∈ E, p i ≤ a + u := by
  have h := (abs_le.mp htv).2
  linarith

#print axioms prob_le_of_reciprocal_le
#print axioms rpow_moment_le_one
#print axioms gap
#print axioms factor_le_of_mul_le
#print axioms split_scale
#print axioms tv_transfer

end IdentityBoundSplitScale
