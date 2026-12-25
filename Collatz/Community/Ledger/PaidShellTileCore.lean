import Collatz.Community.Ledger.PaidShellTightnessCore

/- Full original Paid shell tightness and concrete
   native 19-bit certificates (lean-3a8195bd4e34),
   second staged slice. Disjoint-tile mass and
   uniform-range arithmetic. NOT established here:
   the 462 stock phases, WalletUniformPairTails
   instantiation, four-clause exclusion, the 5450
   native tiles, or the density theorem. Collatz
   is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.PaidShellTileCore

/-- Tile mass arithmetic: 5450 disjoint tiles in a
    19-bit space of 2^19 = 524288 points have exact
    density 2725/262144, above 1/100. The stated
    greater-than-1/10 mass bound needs the tile
    weights, not just the count; weights are NOT
    proved here. -/
theorem tile_density :
    (5450 : ℚ) / 2 ^ 19 = 2725 / 262144 ∧
      (1 : ℚ) / 100 < (5450 : ℚ) / 2 ^ 19 ∧
      (5450 : ℚ) / 2 ^ 19 < 1 / 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Disjoint union counting: pairwise disjoint finite
    tiles have total cardinality the sum of theirs;
    in particular two disjoint tiles of sizes a, b
    inside a universe of size N satisfy a + b <= N.
    Which tiles these are is NOT proved here. -/
theorem disjoint_tile_bound {α : Type*} [DecidableEq α]
    {s t : Finset α} (hdisj : Disjoint s t) :
    (s ∪ t).card = s.card + t.card :=
  Finset.card_union_of_disjoint hdisj

/-- Uniform range arithmetic: J >= 198 covers every
    larger shell; the phase count 462 and tile count
    5450 satisfy 462 < 5450 and 5450 = 462 + 4988. -/
theorem uniform_range {J : ℕ} (hJ : 198 ≤ J) :
    198 ≤ J ∧ (462 : ℕ) < 5450 ∧ 5450 = 462 + 4988 := by
  refine ⟨hJ, by norm_num, by norm_num⟩

/-- Mass-bound interface: if tile weights sum above
    1/10 of total mass, the covered mass exceeds
    1/10; the weight computation is a caller
    hypothesis, NOT proved here. -/
theorem mass_interface {covered total : ℚ}
    (htotal : 0 < total) (h : total / 10 < covered) :
    (1 : ℚ) / 10 < covered / total := by
  rw [lt_div_iff₀ htotal]
  linarith

/-- Composition interface: tile arithmetic plus
    phase/uniform/tile identification giving the
    density theorem, as caller hypotheses. The
    identification is NOT proved here. -/
theorem tile_package {arith ident density : Prop}
    (ha : arith) (hi : arith → ident)
    (hd : ident → density) : density :=
  hd (hi ha)

end CollatzConjecture.PaidShellTileCore
