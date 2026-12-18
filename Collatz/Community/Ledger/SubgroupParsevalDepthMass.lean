import Mathlib

/-!
Subgroup Parseval depth-mass identity, abstract finite core.

Partition a finite index set `s` into fibres of a map `φ : ι → κ`
(the cosets of a subgroup, in the intended application). For rational
weights `a i`, total energy splits exactly into between-fibre (depth)
mass plus within-fibre variance:

  `∑ i ∈ s, (a i)^2
     = ∑ κ ∈ s.image φ, ((∑ i ∈ fibre κ, a i)^2 / (fibre κ).card
                          + ∑ i ∈ fibre κ, (a i - mean κ)^2)`

where `mean κ = (∑ i ∈ fibre κ, a i) / (fibre κ).card`. This is the
finite Parseval/ANOVA decomposition underlying subgroup depth-mass
bookkeeping: the first term is the mass visible at the quotient depth,
the second is the residual mass below that depth. Consequences recorded:
depth mass is at most total energy, and residual mass is nonnegative.

Honest scope: abstract finite core only. Identification of fibres with
actual subgroup cosets, of `a` with Phi profile quantities, and the
UF-mix/StepOnS transport are explicit open links, not proved here.
-/

namespace CollatzConjecture.SubgroupParsevalDepthMass

open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Fibre of `φ` over `κ`, intersected with `s`. -/
def fibre (s : Finset ι) (φ : ι → κ) (k : κ) : Finset ι :=
  s.filter (fun i => φ i = k)

/-- Per-fibre variance identity in Parseval form. -/
theorem fibre_parseval (s : Finset ι) (φ : ι → κ) (a : ι → ℚ) (k : κ)
    (hk : (fibre s φ k).card ≠ 0) :
    ∑ i ∈ fibre s φ k, (a i) ^ 2
      = (∑ i ∈ fibre s φ k, a i) ^ 2 / (fibre s φ k).card
        + ∑ i ∈ fibre s φ k,
            (a i - (∑ j ∈ fibre s φ k, a j) / (fibre s φ k).card) ^ 2 := by
  set F := fibre s φ k with hF
  set n : ℚ := (F.card : ℚ) with hn
  set S : ℚ := ∑ i ∈ F, a i with hS
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact_mod_cast hk
  have hexp : ∀ i ∈ F, (a i - S / n) ^ 2
      = (a i) ^ 2 - 2 * (S / n) * a i + (S / n) ^ 2 := by
    intro i _
    ring
  have hvar : ∑ i ∈ F, (a i - S / n) ^ 2
      = (∑ i ∈ F, (a i) ^ 2) - S ^ 2 / n := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ F, 2 * (S / n) * a i = 2 * (S / n) * S := by
      rw [Finset.mul_sum]
    have h2 : ∑ _i ∈ F, (S / n) ^ 2 = n * (S / n) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← hn]
    rw [h1, h2]
    have e1 : 2 * (S / n) * S = 2 * (S ^ 2 / n) := by
      field_simp
    have e2 : n * (S / n) ^ 2 = S ^ 2 / n := by
      field_simp
    rw [e1, e2]
    ring
  rw [hvar]
  ring

/-- Total Parseval depth-mass decomposition over all fibres. -/
theorem parseval_depth_mass (s : Finset ι) (φ : ι → κ) (a : ι → ℚ) :
    ∑ i ∈ s, (a i) ^ 2
      = ∑ k ∈ s.image φ,
          ((∑ i ∈ fibre s φ k, a i) ^ 2 / (fibre s φ k).card
            + ∑ i ∈ fibre s φ k,
                (a i - (∑ j ∈ fibre s φ k, a j)
                  / (fibre s φ k).card) ^ 2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ)
    (t := s.image φ) (f := fun i => (a i) ^ 2)]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkcard : (fibre s φ k).card ≠ 0 := by
      rw [Finset.card_ne_zero]
      obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp hk
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hik⟩⟩
    exact fibre_parseval s φ a k hkcard
  · intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

/-- Depth (between-fibre) mass is at most total energy. -/
theorem depth_mass_le_total (s : Finset ι) (φ : ι → κ) (a : ι → ℚ) :
    ∑ k ∈ s.image φ,
        (∑ i ∈ fibre s φ k, a i) ^ 2 / (fibre s φ k).card
      ≤ ∑ i ∈ s, (a i) ^ 2 := by
  rw [parseval_depth_mass s φ a, Finset.sum_add_distrib]
  have hnn : 0 ≤ ∑ k ∈ s.image φ, ∑ i ∈ fibre s φ k,
      (a i - (∑ j ∈ fibre s φ k, a j) / (fibre s φ k).card) ^ 2 :=
    Finset.sum_nonneg (fun k _ =>
      Finset.sum_nonneg (fun i _ => sq_nonneg _))
  linarith

end CollatzConjecture.SubgroupParsevalDepthMass
