import Mathlib

namespace CollatzConjecture.Depth18ShapeCountermodel

/-- Abstract extension count: `m` open nodes at depth 18 have
`128 * m` descendant slots at depth 25 (seven binary levels,
`2^7 = 128` slots each). Every count `K` with `0 ≤ K ≤ 128 * m`
is realized by some extension with identical depth-18 data. -/
theorem exists_extension_count {m K : ℕ} (hK : K ≤ 128 * m) :
    ∃ S : Finset (Fin (128 * m)), S.card = K := by
  refine ⟨Finset.univ.image (fun i : Fin K => Fin.castLT i (by omega)), ?_⟩
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only [Fin.castLT, Fin.mk.injEq] at hab
    exact Fin.ext hab

/-- Hence depth-18 shape alone cannot certify the local contraction
`17 * R25 ≤ 13 * R18`: with `m = R18 > 0`, the extension `K = 128 * m`
has identical depth-18 count `m` but violates the inequality, since
`17 * 128 * m > 13 * m`. Exact arithmetic: `17 * 128 = 2176 > 13`. -/
theorem shape_cannot_certify_contraction {m : ℕ} (hm : 0 < m) :
    ∃ K : ℕ, K ≤ 128 * m ∧ ¬ 17 * K ≤ 13 * m := by
  refine ⟨128 * m, le_refl _, ?_⟩
  omega

/-- Same conclusion packaged with the realizing extension set. -/
theorem exists_violating_extension {m : ℕ} (hm : 0 < m) :
    ∃ S : Finset (Fin (128 * m)), ¬ 17 * S.card ≤ 13 * m := by
  obtain ⟨S, hS⟩ := exists_extension_count (m := m) (K := 128 * m) (le_refl _)
  exact ⟨S, by rw [hS]; omega⟩

end CollatzConjecture.Depth18ShapeCountermodel
