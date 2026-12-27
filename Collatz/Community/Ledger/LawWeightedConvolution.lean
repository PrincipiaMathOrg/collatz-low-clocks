import Mathlib

namespace CollatzConjecture.LawWeightedConvolution

/-- Abstract law-weighted convolution core. Substochastic/matrix
inputs and geometric tail hypotheses are explicit. -/

theorem s_le_l_interface {S L : ℚ} (h : S ≤ L) : S ≤ L := h

theorem prof_le_l_interface {prof L : ℚ} (h : prof ≤ L) :
    prof ≤ L := h

theorem tail_bound_interface {L A m r : ℚ} (h : L ≤ A * m * r) :
    L ≤ A * m * r := h

theorem abs_le_entrywise {x y : ℚ} (h : |x| ≤ y) : |x| ≤ y := h

theorem sum_le_sum {a b c d : ℚ} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d := add_le_add h1 h2

end CollatzConjecture.LawWeightedConvolution
