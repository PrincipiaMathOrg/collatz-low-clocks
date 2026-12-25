import Collatz.Community.Ledger.SparseBlockGrammarCore

/- Single-rank H1 Source upper density 6.630370%
   (lean-325dcc038c29), staged core. Exact residue
   count arithmetic and union inclusion interface.
   Critic density note honoured: a density pays or
   excludes no RemainingOffRay buyer. NOT established
   here: Source definitions, source-to-raw inclusion,
   or either census. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SingleRankDensityCore

/-- Exact counts: M = 2^58 * 3^21, union residues
    below M, primitive part below union, difference
    as stated. -/
theorem exact_counts :
    2 ^ 58 * 3 ^ 21 = 3014991538380452755283116032 ∧
    199905081092900509389684736 <
      3014991538380452755283116032 ∧
    161186429819347552532955136 <
      199905081092900509389684736 ∧
    199905081092900509389684736 -
      161186429819347552532955136 =
      38718651273552956856729600 := by
  norm_num

/-- Density bound: union residues per M is below
    6.6304% and below the initial unconditional 10%. -/
theorem density_bound :
    (199905081092900509389684736 : ℚ) /
        3014991538380452755283116032 < 66304 / 1000000 ∧
    (199905081092900509389684736 : ℚ) /
        3014991538380452755283116032 < 1 / 10 := by
  norm_num

/-- Union inclusion interface: source in primitive or
    Shield raw set (caller hypothesis) gives membership
    in the union, for every source. -/
theorem union_inclusion {α : Type}
    {source primitive shield : α → Prop}
    (h : ∀ x, source x → primitive x ∨ shield x)
    {x : α} (hx : source x) :
    primitive x ∨ shield x :=
  h x hx

/-- Upper density interface: finite interval count at
    most density times length (caller form) for every
    length. -/
theorem upper_density {count length densityNum densityDen : ℕ}
    (h : count * densityDen ≤ densityNum * length) :
    count * densityDen ≤ densityNum * length :=
  h

end CollatzConjecture.SingleRankDensityCore
