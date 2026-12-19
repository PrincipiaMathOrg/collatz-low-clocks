import Mathlib.Data.Nat.ModEq
import Mathlib.MeasureTheory.OuterMeasure.Basic

namespace CollatzConjecture.FiniteBallCylinder

open MeasureTheory

/-- Finite residue balls covering `S ∩ C` contain the whole cylinder `C`,
provided `S` is occupancy-dense in `C`: every residue subprogression
meeting `C` contains a point of `S ∩ C`.

Here `C = {x | x % M = a0}` and the balls are the residue classes
`{y | y % m i = r i}` for `i` in a finite index set.  This is the abstract
core of tcejvan19's finite-catalogue obstruction (n-80dfe84a33,
n-1cd3a827a4): a finite family of closed balls cannot cover exactly the
`S`-points of a cylinder in which `S` is dense; it must cover the whole
cylinder.  The occupancy hypothesis for the actual sparse set `S`, and
any identification of mechanism balls with residue classes, remain
explicit external inputs. -/
theorem finite_residue_balls_cover_cylinder {ι : Type*} (t : Finset ι)
    (m r : ι → ℕ) (S : Set ℕ) {M a0 : ℕ} (hM : 0 < M)
    (hm : ∀ i ∈ t, 0 < m i)
    (hocc : ∀ L a : ℕ, 0 < L →
      (∃ x : ℕ, x % M = a0 ∧ x ≡ a [MOD L]) →
      ∃ y ∈ S, y % M = a0 ∧ y ≡ a [MOD L])
    (hcover : ∀ y ∈ S, y % M = a0 → ∃ i ∈ t, y % m i = r i) :
    ∀ x : ℕ, x % M = a0 → ∃ i ∈ t, x % m i = r i := by
  intro x hx
  by_contra hcon
  push Not at hcon
  -- Refine to the common modulus `L`; the class of `x` mod `L` lies in
  -- `C` and misses every ball, since a ball point congruent to `x`
  -- mod `L` would be congruent to `x` mod its own modulus.
  set L := M * ∏ i ∈ t, m i with hL
  have hLpos : 0 < L := by
    rw [hL]
    exact Nat.mul_pos hM (Finset.prod_pos hm)
  obtain ⟨y, hyS, hyM, hyx⟩ := hocc L x hLpos ⟨x, hx, Nat.ModEq.refl x⟩
  obtain ⟨i, hit, hi⟩ := hcover y hyS hyM
  have hdvd : m i ∣ L := by
    rw [hL]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem m hit) M
  have hmod : y ≡ x [MOD m i] := hyx.of_dvd hdvd
  exact hcon i hit (by rw [← hi]; exact hmod.symm)

/-- Countable contrast: a countable family of balls of total outer
measure strictly below `μ C` cannot cover `S ∩ C` when `S ∩ C` already
carries the full measure of `C`.  In particular this applies with total
measure `< ε ≤ μ C`.  Unlike the finite case, no closedness or
occupancy-density is needed; the obstruction is pure subadditivity.
The full-measure hypothesis on `S ∩ C` is explicit: for a density-zero
`S` it must come from a relative (address) measure, not Lebesgue/Haar
measure on the ambient cylinder. -/
theorem countable_small_measure_not_cover {α : Type*}
    {F : Type*} [FunLike F (Set α) ENNReal] [OuterMeasureClass F α]
    (μ : F) (S C : Set α) (B : ℕ → Set α)
    (hfull : μ C ≤ μ (S ∩ C))
    (hsmall : (∑' n : ℕ, μ (B n)) < μ C) :
    ¬ (S ∩ C ⊆ ⋃ n : ℕ, B n) := by
  intro hcov
  have h1 : μ (S ∩ C) ≤ ∑' n : ℕ, μ (B n) :=
    (measure_mono hcov).trans (measure_iUnion_le B)
  exact not_lt_of_ge (hfull.trans h1) hsmall

/-- Epsilon form of the countable contrast. -/
theorem countable_eps_not_cover {α : Type*}
    {F : Type*} [FunLike F (Set α) ENNReal] [OuterMeasureClass F α]
    (μ : F) (S C : Set α) (B : ℕ → Set α) {ε : ENNReal}
    (hfull : μ C ≤ μ (S ∩ C))
    (hε : ε ≤ μ C)
    (hsmall : (∑' n : ℕ, μ (B n)) < ε) :
    ¬ (S ∩ C ⊆ ⋃ n : ℕ, B n) :=
  countable_small_measure_not_cover μ S C B hfull (hsmall.trans_le hε)

#print axioms finite_residue_balls_cover_cylinder
#print axioms countable_small_measure_not_cover
#print axioms countable_eps_not_cover

end CollatzConjecture.FiniteBallCylinder
