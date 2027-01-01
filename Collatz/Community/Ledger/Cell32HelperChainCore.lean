import Mathlib

namespace Cell32HelperChain

/-- Three helper ratios each strictly below `3e-4 = 3 / 10000` have
total strictly below `9 / 10000`. Identification of the ratios with
the actual cell-32 Floor helpers is an explicit caller hypothesis. -/
theorem three_ratio_total_lt {r1 r2 r3 : ℚ}
    (h1 : r1 < 3 / 10000) (h2 : r2 < 3 / 10000) (h3 : r3 < 3 / 10000) :
    r1 + r2 + r3 < 9 / 10000 := by linarith

/-- Nonnegative helper ratios below `3 / 10000` have product below
`(3 / 10000)^3 = 27 / 10^12`: the strict thinness of the chain. -/
theorem three_ratio_product_lt {r1 r2 r3 : ℚ}
    (h1n : 0 ≤ r1) (h2n : 0 ≤ r2) (h3n : 0 ≤ r3)
    (h1 : r1 < 3 / 10000) (h2 : r2 < 3 / 10000) (h3 : r3 < 3 / 10000) :
    r1 * r2 * r3 < 27 / 10 ^ 12 := by
  have h12 : r1 * r2 < (3 / 10000) * (3 / 10000) :=
    mul_lt_mul'' h1 h2 h1n h2n
  have h123 : r1 * r2 * r3 < (3 / 10000) * (3 / 10000) * (3 / 10000) :=
    mul_lt_mul'' h12 h3 (mul_nonneg h1n h2n) h3n
  norm_num at h123 ⊢
  linarith

/-- Exact joins: chained affine fees compose exactly. If each helper
join is affine with the stated slope/intercept, the three-join chain
is the single affine map with product slope. -/
theorem affine_chain_exact {a1 a2 a3 b1 b2 b3 x : ℚ} :
    a3 * (a2 * (a1 * x + b1) + b2) + b3 =
      (a3 * a2 * a1) * x + (a3 * (a2 * b1 + b2) + b3) := by ring

/-- CheapSix nonpromotion form: if promotion requires total ratio at
least a threshold above `9 / 10000`, three helpers each below
`3 / 10000` cannot promote. The actual CheapSix threshold and
adapter are note-local inputs, not proved here. -/
theorem nonpromotion {r1 r2 r3 t : ℚ}
    (h1 : r1 < 3 / 10000) (h2 : r2 < 3 / 10000) (h3 : r3 < 3 / 10000)
    (ht : 9 / 10000 ≤ t) :
    ¬ t ≤ r1 + r2 + r3 := by
  have h := three_ratio_total_lt h1 h2 h3
  linarith

/-- Conditional package for the Middle adapter: from the three ratio
bounds, total thinness and nonpromotion follow. The Middle adapter
itself remains note-local and unlanded; this core does not land it. -/
theorem adapter_package {r1 r2 r3 t : ℚ}
    (h1 : r1 < 3 / 10000) (h2 : r2 < 3 / 10000) (h3 : r3 < 3 / 10000)
    (ht : 9 / 10000 ≤ t) :
    r1 + r2 + r3 < 9 / 10000 ∧ ¬ t ≤ r1 + r2 + r3 :=
  ⟨three_ratio_total_lt h1 h2 h3, nonpromotion h1 h2 h3 ht⟩

end Cell32HelperChain
