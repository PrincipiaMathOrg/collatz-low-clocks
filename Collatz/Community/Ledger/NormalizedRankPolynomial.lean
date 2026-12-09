import Mathlib
import Collatz.Ledger.RankLift

/-!
# Canonical minimum-normalized rank polynomials

The data are arbitrary natural cumulative exponents. Coprime shape makes
the normalized chronological ranks a permutation; all normalization data
are constructed here, rather than supplied as hypotheses.
-/

namespace CollatzConjecture.NormalizedRankPolynomial

open Polynomial
open Fin.CommRing

def raw (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : ℤ :=
  ((k + 1 : ℕ) : ℤ) * (A i : ℤ) - (i.val : ℤ) * (s : ℤ)

noncomputable def minPoint (k s : ℕ) (A : Fin (k + 1) → ℕ) : Fin (k + 1) :=
  Classical.choose (Finite.exists_min (raw k s A))

noncomputable def baseline (k s : ℕ) (A : Fin (k + 1) → ℕ) : ℤ :=
  raw k s A (minPoint k s A)

theorem baseline_le (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    baseline k s A ≤ raw k s A i :=
  Classical.choose_spec (Finite.exists_min (raw k s A)) i

noncomputable def excess (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : ℕ :=
  (raw k s A i - baseline k s A).toNat

noncomputable def rank (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    Fin (k + 1) :=
  ⟨excess k s A i % (k + 1), Nat.mod_lt _ (by omega)⟩

noncomputable def height (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : ℕ :=
  excess k s A i / (k + 1)

theorem excess_cast (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    (excess k s A i : ℤ) = raw k s A i - baseline k s A := by
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (baseline_le k s A i))

theorem rank_cast (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    rank k s A i = (excess k s A i : Fin (k + 1)) := by
  apply Fin.ext
  simp [rank, Fin.val_natCast]

theorem raw_cast (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    (raw k s A i : Fin (k + 1)) = -(s : Fin (k + 1)) * i := by
  simp only [raw, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Fin.natCast_self, zero_mul, zero_sub, Fin.cast_val_eq_self]
  ring

theorem rank_as_phase (k s : ℕ) (A : Fin (k + 1) → ℕ)
    (hcop : Nat.Coprime s (k + 1)) (i : Fin (k + 1)) :
    rank k s A i =
      RankLift.phaseRank k s hcop i - (baseline k s A : Fin (k + 1)) := by
  have hc := congrArg (fun t : ℤ => (t : Fin (k + 1))) (excess_cast k s A i)
  rw [rank_cast]
  calc
    (excess k s A i : Fin (k + 1)) =
        ((raw k s A i - baseline k s A : ℤ) : Fin (k + 1)) := by
      simpa only [Int.cast_natCast] using hc
    _ = -(s : Fin (k + 1)) * i - (baseline k s A : Fin (k + 1)) := by
      rw [Int.cast_sub, raw_cast]
    _ = _ := by
      rw [RankLift.phaseRank_apply]
      simp [RankLift.rankAt]

theorem rank_injective (k s : ℕ) (A : Fin (k + 1) → ℕ)
    (hcop : Nat.Coprime s (k + 1)) : Function.Injective (rank k s A) := by
  intro i j hij
  apply (RankLift.phaseRank k s hcop).injective
  have h := congrArg (fun r : Fin (k + 1) => r + (baseline k s A : Fin (k + 1))) hij
  simpa only [rank_as_phase k s A hcop, sub_add_cancel] using h

theorem rank_bijective (k s : ℕ) (A : Fin (k + 1) → ℕ)
    (hcop : Nat.Coprime s (k + 1)) : Function.Bijective (rank k s A) := by
  refine ⟨rank_injective k s A hcop, ?_⟩
  intro r
  refine ⟨(RankLift.phaseRank k s hcop).symm
    (r + (baseline k s A : Fin (k + 1))), ?_⟩
  rw [rank_as_phase k s A hcop]
  simp

theorem normalized_clock (k s : ℕ) (A : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    ((k + 1 : ℕ) : ℤ) * (height k s A i : ℤ) + ((rank k s A i).val : ℤ) =
      ((k + 1 : ℕ) : ℤ) * (A i : ℤ) - (i.val : ℤ) * (s : ℤ) -
        baseline k s A := by
  have hn : (k + 1) * height k s A i + (rank k s A i).val = excess k s A i := by
    simpa only [height, rank, Nat.add_comm] using Nat.mod_add_div (excess k s A i) (k + 1)
  have hz : ((k + 1 : ℕ) : ℤ) * (height k s A i : ℤ) +
      ((rank k s A i).val : ℤ) = (excess k s A i : ℤ) := by exact_mod_cast hn
  rw [excess_cast] at hz
  exact hz

noncomputable def polynomial (k s : ℕ) (A : Fin (k + 1) → ℕ) : ℤ[X] :=
  ∑ i, monomial (rank k s A i).val ((2 : ℤ) ^ height k s A i)

theorem coeff_at_rank (k s : ℕ) (A : Fin (k + 1) → ℕ)
    (hcop : Nat.Coprime s (k + 1)) (i : Fin (k + 1)) :
    (polynomial k s A).coeff (rank k s A i).val = (2 : ℤ) ^ height k s A i := by
  classical
  simp only [polynomial, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    have hne : (rank k s A i).val ≠ (rank k s A j).val := by
      intro hv
      exact hji ((rank_injective k s A hcop) (Fin.ext hv)).symm
    simp [coeff_monomial, hne]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem degree_lt (k s : ℕ) (A : Fin (k + 1) → ℕ) :
    (polynomial k s A).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
  classical
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
  intro r hr
  simp only [polynomial, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : r ≠ (rank k s A i).val := by
    have := (rank k s A i).isLt
    omega
  simp [coeff_monomial, hne]

theorem coeff_is_power (k s : ℕ) (A : Fin (k + 1) → ℕ)
    (hcop : Nat.Coprime s (k + 1)) (r : Fin (k + 1)) :
    ∃ H : ℕ, (polynomial k s A).coeff r.val = (2 : ℤ) ^ H := by
  obtain ⟨i, hi⟩ := (rank_bijective k s A hcop).surjective r
  refine ⟨height k s A i, ?_⟩
  simpa only [hi] using coeff_at_rank k s A hcop i

theorem minPoint_excess (k s : ℕ) (A : Fin (k + 1) → ℕ) :
    excess k s A (minPoint k s A) = 0 := by
  simp [excess, baseline]

theorem coeff_zero (k s : ℕ) (A : Fin (k + 1) → ℕ)
    (hcop : Nat.Coprime s (k + 1)) :
    (polynomial k s A).coeff 0 = 1 := by
  have hr : rank k s A (minPoint k s A) = 0 := by
    apply Fin.ext
    simp [rank, minPoint_excess]
  have hh : height k s A (minPoint k s A) = 0 := by
    simp [height, minPoint_excess]
  simpa [hr, hh] using coeff_at_rank k s A hcop (minPoint k s A)

theorem polynomial_ne_zero (k s : ℕ) (A : Fin (k + 1) → ℕ)
    (hcop : Nat.Coprime s (k + 1)) : polynomial k s A ≠ 0 := by
  intro h
  have hc := coeff_zero k s A hcop
  simp [h] at hc


/-- The normalized clock gives the exact group identity at each chronological index. -/
theorem monomial_unit {G : Type*} [CommGroup G]
    (k s : ℕ) (A : Fin (k + 1) → ℕ) (z : G) (i : Fin (k + 1)) :
    (z ^ (k + 1)) ^ height k s A i * z ^ (rank k s A i).val =
      z ^ (-baseline k s A) * (z ^ s) ^ (1 - ((k + 1 : ℕ) : ℤ)) *
        ((z ^ s) ^ (k - i.val) * (z ^ (k + 1)) ^ A i) := by
  have hc := normalized_clock k s A i
  have hsub : ((k - i.val : ℕ) : ℤ) = (k : ℤ) - (i.val : ℤ) := by omega
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  rw [hsub]
  push_cast at hc ⊢
  linear_combination hc

/-- Evaluating at a simultaneous unit root recovers the normalized numerator sum. -/
theorem evaluation_sum {R : Type*} [CommRing R]
    (k s : ℕ) (A : Fin (k + 1) → ℕ) (z : Rˣ)
    (hz2 : (z : R) ^ (k + 1) = 2) (hz3 : (z : R) ^ s = 3) :
    (polynomial k s A).eval₂ (Int.castRingHom R) (z : R) =
      ((z ^ (-baseline k s A) * (z ^ s) ^ (1 - ((k + 1 : ℕ) : ℤ)) : Rˣ) : R) *
        ∑ i : Fin (k + 1), (3 : R) ^ (k - i.val) * (2 : R) ^ A i := by
  classical
  simp only [polynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    map_pow, map_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := congrArg (fun u : Rˣ => (u : R)) (monomial_unit k s A z i)
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hz2, hz3] using h


end CollatzConjecture.NormalizedRankPolynomial
