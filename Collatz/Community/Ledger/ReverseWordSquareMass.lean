import Mathlib

/-!
Reverse-word square mass, abstract finite core.

First-hit gap words form a prefix-free family. Each word `w` carries mass
`m w = λ * (3/4) ^ d w`. This file formalizes exactly the abstract steps:

* `PrefixFree`: no word in the family is a proper prefix of another.
* `square_mass_le`: if every mass is between `0` and `b` and the total mass
  is at most `b` (explicit hypotheses), then the square mass
  `∑ w, (m w) ^ 2 ≤ b ^ 2`.
* `word_mass_sq`: `(λ * (3/4) ^ d) ^ 2 = λ ^ 2 * (9/16) ^ d`.
* `union_density_le`: if each word's set occupies at most fraction `m w` of
  a fibre `F` (explicit hypothesis) and total mass is at most `b`, the union
  occupies at most fraction `b` of `F`.

Honest scope: abstract core only. That concrete first-hit gap words are
prefix-free, their depth/mass assignment, the total-mass bound, and the
per-word fibre bounds are explicit hypotheses here, not proved.
-/

namespace CollatzConjecture.ReverseWordSquareMass

open Finset

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- A finite family of words is prefix-free if no word is a prefix of a
different word in the family. -/
def PrefixFree (S : Finset (List α)) : Prop :=
  ∀ w ∈ S, ∀ v ∈ S, w ≠ v → ¬ w <+: v

/-- Square-mass bound: nonnegative masses, each at most `b`, total at most
`b`, give square mass at most `b ^ 2`. All bounds are explicit hypotheses. -/
theorem square_mass_le (s : Finset ι) (m : ι → ℚ) (b : ℚ)
    (hm0 : ∀ i ∈ s, 0 ≤ m i) (hmb : ∀ i ∈ s, m i ≤ b)
    (hsum : ∑ i ∈ s, m i ≤ b) :
    ∑ i ∈ s, (m i) ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := le_trans (Finset.sum_nonneg hm0) hsum
  have hterm : ∀ i ∈ s, (m i) ^ 2 ≤ b * m i := by
    intro i hi
    have h := mul_le_mul_of_nonneg_right (hmb i hi) (hm0 i hi)
    calc (m i) ^ 2 = m i * m i := by ring
      _ ≤ b * m i := h
  calc ∑ i ∈ s, (m i) ^ 2 ≤ ∑ i ∈ s, b * m i := Finset.sum_le_sum hterm
    _ = b * ∑ i ∈ s, m i := by rw [Finset.mul_sum]
    _ ≤ b * b := mul_le_mul_of_nonneg_left hsum hb
    _ = b ^ 2 := by ring

/-- Word mass squared: `(λ * (3/4) ^ d) ^ 2 = λ ^ 2 * (9/16) ^ d`. -/
theorem word_mass_sq (lam : ℚ) (d : ℕ) :
    (lam * (3 / 4 : ℚ) ^ d) ^ 2 = lam ^ 2 * (9 / 16 : ℚ) ^ d := by
  rw [mul_pow]
  congr 1
  rw [← pow_mul, mul_comm d 2, pow_mul]
  norm_num

/-- Packaged word form: masses `λ * (3/4) ^ d w` with total at most `b` and
each at most `b` (explicit hypotheses) have square mass at most `b ^ 2`,
with each term rewritten as `λ ^ 2 * (9/16) ^ d w`. -/
theorem word_square_mass_le (s : Finset ι) (lam : ℚ) (d : ι → ℕ) (b : ℚ)
    (hlam : 0 ≤ lam)
    (hmb : ∀ i ∈ s, lam * (3 / 4 : ℚ) ^ d i ≤ b)
    (hsum : ∑ i ∈ s, lam * (3 / 4 : ℚ) ^ d i ≤ b) :
    ∑ i ∈ s, lam ^ 2 * (9 / 16 : ℚ) ^ d i ≤ b ^ 2 := by
  have hm0 : ∀ i ∈ s, 0 ≤ lam * (3 / 4 : ℚ) ^ d i := by
    intro i _
    positivity
  have h := square_mass_le s (fun i => lam * (3 / 4 : ℚ) ^ d i) b hm0 hmb hsum
  refine le_trans ?_ h
  apply Finset.sum_le_sum
  intro i _
  rw [word_mass_sq]

/-- Union density bound: per-word fibre fractions at most `m w` (explicit
hypothesis) and total mass at most `b` give union fraction at most `b`. -/
theorem union_density_le (s : Finset ι) (F : Finset α) (A : ι → Finset α)
    (m : ι → ℚ) (b : ℚ) (hF : 0 < F.card)
    (hA : ∀ i ∈ s, ((A i).card : ℚ) ≤ m i * F.card)
    (hsum : ∑ i ∈ s, m i ≤ b) :
    ((s.biUnion A).card : ℚ) / F.card ≤ b := by
  have hcard : ((s.biUnion A).card : ℚ) ≤ ∑ i ∈ s, ((A i).card : ℚ) := by
    have h := Finset.card_biUnion_le (s := s) (t := A)
    calc ((s.biUnion A).card : ℚ) ≤ ((∑ i ∈ s, (A i).card : ℕ) : ℚ) := by
          exact_mod_cast h
      _ = ∑ i ∈ s, ((A i).card : ℚ) := by push_cast; ring
  have hsum' : (∑ i ∈ s, ((A i).card : ℚ)) ≤ b * F.card := by
    calc (∑ i ∈ s, ((A i).card : ℚ)) ≤ ∑ i ∈ s, m i * F.card :=
          Finset.sum_le_sum hA
      _ = (∑ i ∈ s, m i) * F.card := by rw [Finset.sum_mul]
      _ ≤ b * F.card := by
          apply mul_le_mul_of_nonneg_right hsum
          positivity
  have hFq : (0 : ℚ) < F.card := by exact_mod_cast hF
  rw [div_le_iff₀ hFq]
  exact le_trans hcard hsum'

end CollatzConjecture.ReverseWordSquareMass
