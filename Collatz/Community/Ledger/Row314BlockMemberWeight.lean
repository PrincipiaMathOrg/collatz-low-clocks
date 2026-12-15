import Collatz.Community.Ledger.BatchDistinctPrice

/-! # Block members of the (2;1,4) row have the stock weight at the Row-314 batch rank

Part lean-ea1b9cd87081 (from n-21f5b68a25 / n-8f95647c11). For the batch weight
`W = Row314BatchPointed.weight` (the price of `BatchDistinctPrice`):

* `block_not_live`: a block member `c = 10 + 144 k` (`c % 144 = 10`) is never
  `ThreeRow224Price.Live`, since `c % 288 ∈ {10, 154}`.
* `nonlive_weight`, `block_weight`: every non-live `c` has exactly the stock weight
  `W c = Ceil * L^4 * w303 c`, with `Ceil = K * C` and `L = ThreeRow224Closed.scale = 2^78`.
* `scale_four`: `2^312 = L^4`, so the block factor exceeds `2^308`.
* `nonlive_compare`: between two non-live arguments, `W c < W p ↔ w303 c < w303 p`.
  The batch rank adds nothing to the stock order there.
* `block_price`: any `p` with `W c < W p` at a block member `c` has
  `Ceil * L^4 * w303 c < W p`, so `2^312 * c < W p`.
  For a live `p` (`ThreeRow224Price.Live`), `W p = price p * p` (`ThreeRow224Price.at_live`), so its
  price-times-size must exceed `Ceil * 2^312 * w303 c`.
-/

namespace CollatzConjecture.Row314BlockMemberWeight
open BatchDistinctPrice (K W)

set_option exponentiation.threshold 2048
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

abbrev C : ℕ := Row314TariffBottom.ceiling Row314FootRank.high
abbrev L : ℕ := ThreeRow224Closed.scale

theorem scale_four : L^4 = 2^312 := by
  show (2^78)^4 = 2^312
  rw [← pow_mul]

theorem block_not_live {c : ℕ} (h : c%144=10) : ¬ThreeRow224Price.Live c := by
  rintro ⟨_, row⟩
  omega

theorem nonlive_weight {c : ℕ} (live : ¬ThreeRow224Price.Live c) :
    W c = (K*C)*L^4 * ThreeRow303Closed.weight c := by
  classical
  change ThreeRow224Price.W _ ((K*C)*L^4) c = _
  delta ThreeRow224Price.W
  rw [ite_eq_right live]

theorem block_weight {c : ℕ} (h : c%144=10) :
    W c = (K*C)*L^4 * ThreeRow303Closed.weight c :=
  nonlive_weight (block_not_live h)

private theorem factor_pos : 0 < (K*C)*L^4 := by
  apply Nat.mul_pos (Nat.mul_pos (by decide) (by decide))
  rw [scale_four]; exact Nat.two_pow_pos _

theorem nonlive_compare {c p : ℕ} (hc : ¬ThreeRow224Price.Live c) (hp : ¬ThreeRow224Price.Live p) :
    W c < W p ↔ ThreeRow303Closed.weight c < ThreeRow303Closed.weight p := by
  rw [nonlive_weight hc, nonlive_weight hp]
  exact Nat.mul_lt_mul_left factor_pos

theorem block_price {c p : ℕ} (h : c%144=10) (lt : W c < W p) :
    (K*C)*L^4 * ThreeRow303Closed.weight c < W p ∧ 2^312 * c < W p := by
  rw [block_weight h] at lt
  refine ⟨lt, lt_of_le_of_lt ?_ lt⟩
  rw [← scale_four]
  have kc : 1 ≤ K*C := Nat.mul_pos (by decide) (by decide)
  calc L^4 * c ≤ (K*C) * (L^4 * c) := Nat.le_mul_of_pos_left _ kc
    _ = (K*C)*L^4 * c := by ring
    _ ≤ (K*C)*L^4 * ThreeRow303Closed.weight c :=
      Nat.mul_le_mul_left _ (BatchDistinctPrice.stockFloor c)

#print axioms block_not_live
#print axioms block_weight
#print axioms nonlive_compare
#print axioms block_price
end CollatzConjecture.Row314BlockMemberWeight
