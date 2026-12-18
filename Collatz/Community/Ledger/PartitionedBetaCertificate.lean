import Mathlib

/-!
Abstract partitioned beta certificate + refinement averaging
(lean-4c0a334abf42, source thinking-d n-d7ffa022e8).

Finite cells partitioned by block : ι → κ, phi d c : ι → ℝ,
per-block slopes beta : κ → ℝ, constant B.
(a) Partitioned sufficiency: pointwise certificates
c i - beta (block i) * d i <= B * phi i plus per-block
mu(d) = 0 give mu(c) <= B * mu(phi) for mu >= 0.
(b) Tolerance form: per-block |mu(d)| <= tau * mu(phi)
gives mu(c) <= B * mu(phi)
  + tau * ∑ k, |beta k| * (per-block mu(phi)).
(c) Refinement averaging: a phi-weighted average of subcell
residuals is at most some subcell residual.
No census constants; consumer identification is explicit.
Companion to DualBetaCertificate (lean-1046a59c404b).
-/

namespace PartitionedBetaCertificate

open Finset

/-- Regrouping helper: ∑ i, beta (block i) * (mu i * d i)
equals ∑ k, beta k * (per-block ∑ mu * d). -/
theorem beta_sum_regroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (block : ι → κ) (beta : κ → ℝ)
    (mu d : ι → ℝ) :
    ∑ i, beta (block i) * (mu i * d i)
      = ∑ k, beta k *
          ∑ i ∈ Finset.univ.filter (fun i => block i = k),
            mu i * d i := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := block) (t := Finset.univ)
    (fun i _ => Finset.mem_univ (block i))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [hi.2]

/-- (a) Partitioned sufficiency. -/
theorem mu_c_le_of_partitioned_certificate
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (block : ι → κ) (phi d c mu : ι → ℝ) (B : ℝ)
    (beta : κ → ℝ)
    (hcert : ∀ i, c i - beta (block i) * d i ≤ B * phi i)
    (hmu : ∀ i, 0 ≤ mu i)
    (hblock : ∀ k,
      ∑ i ∈ Finset.univ.filter (fun i => block i = k),
        mu i * d i = 0) :
    ∑ i, mu i * c i ≤ B * ∑ i, mu i * phi i := by
  have hsum : ∑ i, mu i * (c i - beta (block i) * d i)
      ≤ ∑ i, mu i * (B * phi i) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hcert i) (hmu i)
  have hleft : ∑ i, mu i * (c i - beta (block i) * d i)
      = ∑ i, mu i * c i
        - ∑ i, beta (block i) * (mu i * d i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hzero : ∑ i, beta (block i) * (mu i * d i) = 0 := by
    rw [beta_sum_regroup]
    apply Finset.sum_eq_zero
    intro k _
    rw [hblock k, mul_zero]
  have hright : ∑ i, mu i * (B * phi i)
      = B * ∑ i, mu i * phi i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hleft, hright, hzero, sub_zero] at hsum
  exact hsum

/-- (b) Tolerance form.  Per-block mu(phi) sums are written
out; phi positivity is not needed given the tolerance
hypothesis as stated. -/
theorem mu_c_le_of_partitioned_certificate_tolerance
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (block : ι → κ) (phi d c mu : ι → ℝ) (B tau : ℝ)
    (beta : κ → ℝ)
    (hcert : ∀ i, c i - beta (block i) * d i ≤ B * phi i)
    (hmu : ∀ i, 0 ≤ mu i)
    (htol : ∀ k,
      |∑ i ∈ Finset.univ.filter (fun i => block i = k),
          mu i * d i|
        ≤ tau * ∑ i ∈ Finset.univ.filter (fun i => block i = k),
            mu i * phi i) :
    ∑ i, mu i * c i ≤ B * ∑ i, mu i * phi i
      + tau * ∑ k, |beta k| *
          ∑ i ∈ Finset.univ.filter (fun i => block i = k),
            mu i * phi i := by
  have hsum : ∑ i, mu i * (c i - beta (block i) * d i)
      ≤ ∑ i, mu i * (B * phi i) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hcert i) (hmu i)
  have hleft : ∑ i, mu i * (c i - beta (block i) * d i)
      = ∑ i, mu i * c i
        - ∑ i, beta (block i) * (mu i * d i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : ∑ i, mu i * (B * phi i)
      = B * ∑ i, mu i * phi i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hleft, hright] at hsum
  -- Bound the beta term block by block.
  have hbeta : ∑ i, beta (block i) * (mu i * d i)
      ≤ tau * ∑ k, |beta k| *
          ∑ i ∈ Finset.univ.filter (fun i => block i = k),
            mu i * phi i := by
    rw [beta_sum_regroup, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have h1 : beta k *
        (∑ i ∈ Finset.univ.filter (fun i => block i = k),
          mu i * d i)
        ≤ |beta k| *
          |∑ i ∈ Finset.univ.filter (fun i => block i = k),
            mu i * d i| := by
      have := le_abs_self (beta k *
        ∑ i ∈ Finset.univ.filter (fun i => block i = k),
          mu i * d i)
      rwa [abs_mul] at this
    have h2 : |beta k| *
        |∑ i ∈ Finset.univ.filter (fun i => block i = k),
          mu i * d i|
        ≤ |beta k| * (tau *
          ∑ i ∈ Finset.univ.filter (fun i => block i = k),
            mu i * phi i) :=
      mul_le_mul_of_nonneg_left (htol k) (abs_nonneg _)
    have h3 : tau * (|beta k| *
        ∑ i ∈ Finset.univ.filter (fun i => block i = k),
          mu i * phi i)
        = |beta k| * (tau *
          ∑ i ∈ Finset.univ.filter (fun i => block i = k),
            mu i * phi i) := by ring
    linarith [h1, h2, h3.le]
  linarith [hsum, hbeta]

/-- (c) Refinement averaging: for a nonempty finite family
with phi > 0, some residual r j is at least the phi-weighted
average (∑ phi * r) / (∑ phi). -/
theorem exists_residual_ge_weighted_average
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (phi r : ι → ℝ) (hphi : ∀ i, 0 < phi i) :
    ∃ j, (∑ i, phi i * r i) / (∑ i, phi i) ≤ r j := by
  by_contra h
  push_neg at h
  have hsumphi : 0 < ∑ i, phi i :=
    Finset.sum_pos (fun i _ => hphi i) Finset.univ_nonempty
  have hlt : ∑ i, phi i * r i
      < ∑ i, phi i * ((∑ i, phi i * r i) / (∑ i, phi i)) :=
    Finset.sum_lt_sum
      (fun i _ => le_of_lt (mul_lt_mul_of_pos_left (h i) (hphi i)))
      ⟨Classical.arbitrary ι, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (h _) (hphi _)⟩
  rw [← Finset.sum_mul, mul_div_cancel₀ _ (ne_of_gt hsumphi)] at hlt
  exact lt_irrefl _ hlt

#print axioms beta_sum_regroup
#print axioms mu_c_le_of_partitioned_certificate
#print axioms mu_c_le_of_partitioned_certificate_tolerance
#print axioms exists_residual_ge_weighted_average

end PartitionedBetaCertificate
