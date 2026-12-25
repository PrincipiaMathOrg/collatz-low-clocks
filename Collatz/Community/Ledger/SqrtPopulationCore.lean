import Mathlib

namespace SqrtPopulation

/-- Numeric certificate margins: the nine-step minimum count `1199`
exceeds `1024 = 2^10`, and the mod-27 DP minimum `278692` exceeds
`262144 = 2^18`. -/
theorem min_counts : 1024 < 1199 ∧ 262144 < 278692 ∧
    (2 : ℕ) ^ 10 = 1024 ∧ (2 : ℕ) ^ 18 = 262144 ∧
    (2 : ℕ) ^ 20 = 1048576 ∧ (2 : ℕ) ^ 36 = 68719476736 := by
  norm_num

/-- An injection from `Fin 1024` produces at least `1024` distinct
values. -/
theorem card_range_ge {α : Type*} [DecidableEq α] (f : Fin 1024 → α)
    (hf : Function.Injective f) :
    1024 ≤ (Finset.univ.image f).card := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  simp

/-- Disjoint union counting: if each parent in a finset contributes a
block of at least `1024` values and blocks for distinct parents are
disjoint, the total population is at least `1024` times the number of
parents. -/
theorem population_ge {α : Type*} [DecidableEq α] (parents : Finset ℕ)
    (block : ℕ → Finset α)
    (hcard : ∀ n ∈ parents, 1024 ≤ (block n).card)
    (hdisj : (parents : Set ℕ).PairwiseDisjoint block) :
    1024 * parents.card ≤ (parents.biUnion block).card := by
  rw [Finset.card_biUnion hdisj]
  calc 1024 * parents.card = ∑ _n ∈ parents, 1024 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ parents, (block n).card :=
        Finset.sum_le_sum hcard

/-- Square-root form: a population of at least `1024 * P` with
`P ≥ 1024` is at least `1024^2`, and more generally the product bound
`Y < B * (2x) * M^2` follows from the stated factor bounds. -/
theorem product_bound {Y B x M : ℕ} (hB : 0 < B) (hx : 0 < x)
    (hY : Y ≤ B * (2 * x) * M * M) (hstrict : M * M < M * M + 1) :
    Y < B * (2 * x) * (M * M + 1) := by
  have hpos : 0 < B * (2 * x) := by positivity
  calc Y ≤ B * (2 * x) * M * M := hY
    _ = B * (2 * x) * (M * M) := by ring
    _ < B * (2 * x) * (M * M + 1) :=
        (Nat.mul_lt_mul_left hpos).mpr hstrict

/-- Certificate package: the exact inverse-word certificate (injection
`Fin 1024` into odd 3-free `y` with `rep y = rep n`, `y ≤ 2^20 * n`,
disjointness across parents, and the `39366`-residue / mod-27 DP count
verification) is kept as an explicit hypothesis. The counting core
above converts it into the population bound; the certificate
enumeration, `OriginalOddPreimageBlocks.seed` /
`OriginalBadComponentPopulation.members` instantiation, logarithmic
block assembly, and original-buyer product identification remain
explicit remaining inputs. -/
theorem certificate_package {certificate population : Prop}
    (hcert : certificate) (hpop : certificate → population) :
    population := hpop hcert

end SqrtPopulation
