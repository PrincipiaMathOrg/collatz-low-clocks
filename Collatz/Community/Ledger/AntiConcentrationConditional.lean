import Mathlib

/-! Anti-concentration conditional lemma (delegate
lean-ebfa67ca274a).

Finite atom-bound form of the local-limit anti-concentration
input: a probability weight `p` on a finite set whose atoms are
all at most `M` puts mass at most `|A| * M` on any subset `A`;
hence a short interval / small target set of size at most `k`
has mass at most `k * M`, and its complement has mass at least
`1 - k * M` (positive when `k * M < 1`). The conditional form
records the same bound after conditioning on an event of mass
at least `δ > 0`, at the cost of the factor `1 / δ`.

Identifying the concrete merger-template distribution, its atom
bound `M` (the local-limit input), and the StepOnS consumer with
`p`, `M` here is an explicit unproved input; the source part
states no definitions. Nothing here proves StepOnS or Collatz. -/

namespace CollatzConjecture.AntiConcentrationConditional

open Finset

/-- Atom bound implies subset mass bound. -/
theorem mass_le_card_mul {ι : Type*} [DecidableEq ι] (S A : Finset ι) (p : ι → ℝ)
    {M : ℝ} (hM : ∀ i ∈ S, p i ≤ M) (hAS : A ⊆ S) :
    (∑ i ∈ A, p i) ≤ (A.card : ℝ) * M := by
  calc (∑ i ∈ A, p i) ≤ ∑ _i ∈ A, M :=
        Finset.sum_le_sum (fun i hi => hM i (hAS hi))
    _ = (A.card : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Small target sets have small mass: `|A| ≤ k` gives mass
at most `k * M` (for `M ≥ 0`). -/
theorem mass_le_of_card_le {ι : Type*} [DecidableEq ι] (S A : Finset ι) (p : ι → ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i ∈ S, p i ≤ M) (hAS : A ⊆ S)
    {k : ℕ} (hk : A.card ≤ k) :
    (∑ i ∈ A, p i) ≤ (k : ℝ) * M :=
  le_trans (mass_le_card_mul S A p hM hAS)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hM0)

/-- Complement mass lower bound for a probability weight:
mass outside a small target is at least `1 - k * M`. -/
theorem compl_mass_ge {ι : Type*} [DecidableEq ι] (S A : Finset ι) (p : ι → ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i ∈ S, p i ≤ M) (hAS : A ⊆ S)
    (hprob : (∑ i ∈ S, p i) = 1)
    {k : ℕ} (hk : A.card ≤ k) :
    1 - (k : ℝ) * M ≤ ∑ i ∈ S \ A, p i := by
  have hsplit : (∑ i ∈ S, p i)
      = (∑ i ∈ S \ A, p i) + ∑ i ∈ A, p i :=
    (Finset.sum_sdiff hAS).symm
  have hA := mass_le_of_card_le S A p hM0 hM hAS hk
  linarith

/-- Conditional anti-concentration: conditioning on an event
`E` of mass at least `δ > 0` inflates the small-target bound
by at most `1 / δ`. Here the conditional mass of `A` given `E`
is `(∑ i ∈ A ∩ E, p i) / (∑ i ∈ E, p i)`. -/
theorem cond_mass_le {ι : Type*} [DecidableEq ι] (S A E : Finset ι) (p : ι → ℝ)
    {M δ : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i ∈ S, p i ≤ M)
    (hAS : A ⊆ S) (hES : E ⊆ S)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (hδ : 0 < δ) (hE : δ ≤ ∑ i ∈ E, p i)
    {k : ℕ} (hk : A.card ≤ k) :
    (∑ i ∈ A ∩ E, p i) / (∑ i ∈ E, p i) ≤ (k : ℝ) * M / δ := by
  have hAE : A ∩ E ⊆ S := fun i hi =>
    hAS (Finset.mem_inter.mp hi).1
  have hcard : (A ∩ E).card ≤ k :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hk
  have hnum : (∑ i ∈ A ∩ E, p i) ≤ (k : ℝ) * M :=
    mass_le_of_card_le S (A ∩ E) p hM0 hM hAE hcard
  have hnum0 : 0 ≤ ∑ i ∈ A ∩ E, p i :=
    Finset.sum_nonneg (fun i hi => hp i (hAE hi))
  have hEpos : 0 < ∑ i ∈ E, p i := lt_of_lt_of_le hδ hE
  rw [div_le_div_iff₀ hEpos hδ]
  calc (∑ i ∈ A ∩ E, p i) * δ
      ≤ ((k : ℝ) * M) * (∑ i ∈ E, p i) := by
        apply mul_le_mul hnum hE hδ.le
        exact mul_nonneg (by exact_mod_cast Nat.zero_le k) hM0
    _ = (k : ℝ) * M * (∑ i ∈ E, p i) := by ring

end CollatzConjecture.AntiConcentrationConditional
