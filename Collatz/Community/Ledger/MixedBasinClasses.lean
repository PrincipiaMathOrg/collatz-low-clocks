import Collatz.Community.Ledger.MixedBasinTransport
import Collatz.Community.Ledger.TernaryUnitClassDensity


namespace CollatzConjecture.MixedBasinDensity

/-- Finite residue classes allow a single positive constant and cutoff for
all classes of one fixed modulus. -/
theorem uniform_density_of_all {m : ℕ} (hm : 0 < m)
    (h : ∀ b : ℕ, PositiveDensity m b) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ b : ℕ, ∀ N ≥ N₀,
      δ * N ≤ ((sources m b N).card : ℝ) := by
  have hfinite (q : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ,
      ∀ b < q, ∀ N ≥ N₀, δ * N ≤ ((sources m b N).card : ℝ) := by
    induction q with
    | zero => exact ⟨1, by norm_num, 0, fun b hb => by omega⟩
    | succ q ih =>
      obtain ⟨δ₀, hδ₀, N₀, h₀⟩ := ih
      obtain ⟨δ₁, hδ₁, N₁, h₁⟩ := h q
      refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, max N₀ N₁, ?_⟩
      intro b hb N hN
      by_cases he : b = q
      · rw [he]
        exact (mul_le_mul_of_nonneg_right (min_le_right δ₀ δ₁) (Nat.cast_nonneg N)).trans
          (h₁ N (by omega))
      · exact (mul_le_mul_of_nonneg_right (min_le_left δ₀ δ₁) (Nat.cast_nonneg N)).trans
          (h₀ b (by omega) N (by omega))
  obtain ⟨δ, hδ, N₀, hN₀⟩ := hfinite m
  refine ⟨δ, hδ, N₀, ?_⟩
  intro b N hN
  have hcount := hN₀ (b % m) (Nat.mod_lt b hm) N hN
  have he : sources m (b % m) N = sources m b N :=
    sources_congr (Nat.mod_mod b m) N
  rwa [he] at hcount

#print axioms uniform_density_of_all

end CollatzConjecture.MixedBasinDensity

namespace CollatzConjecture.MixedBasinDensity

/-- The separately authored accepted unit-class density theorem supplies the
entire base input. No analytic or unproved convergence hypothesis remains. -/
theorem unit_ternary_density : UnitTernaryDensity := by
  intro j b hj hb
  simpa only [PositiveDensity, sources] using
    UnitClassDensity.unit_class_basin_lower_density j b (by omega) hb

theorem every_mixed_class (k j b : ℕ) : PositiveDensity (2 ^ k * 3 ^ j) b :=
  mixed_density_of_units unit_ternary_density k j b

/-- One positive constant and cutoff work for EVERY residue class of a fixed
mixed modulus, including zero residues and multiples of three. -/
theorem all_mixed_residue_classes (k j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ b : ℕ, ∀ N ≥ N₀,
      δ * N ≤ ((sources (2 ^ k * 3 ^ j) b N).card : ℝ) :=
  uniform_density_of_all (by positivity) (every_mixed_class k j)

theorem mixed_class_annuli (k j b : ℕ) :
    ∃ L : ℕ, 2 ≤ L ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      N ≤ (annulusSources (2 ^ k * 3 ^ j) b N (L * N)).card :=
  annulus_density (every_mixed_class k j b)

theorem arbitrarily_large_in_every_class (k j b R : ℕ) :
    ∃ n : ℕ, R < n ∧ n % (2 ^ k * 3 ^ j) = b % (2 ^ k * 3 ^ j) ∧ ReachesOne n :=
  unbounded_sources (every_mixed_class k j b) R

theorem every_dyadic_class (k b : ℕ) : PositiveDensity (2 ^ k) b := by
  simpa only [pow_zero, mul_one] using every_mixed_class k 0 b

theorem every_ternary_class (j b : ℕ) : PositiveDensity (3 ^ j) b := by
  simpa only [pow_zero, one_mul] using every_mixed_class 0 j b

#print axioms unit_ternary_density
#print axioms all_mixed_residue_classes
#print axioms mixed_class_annuli
#print axioms arbitrarily_large_in_every_class

end CollatzConjecture.MixedBasinDensity
