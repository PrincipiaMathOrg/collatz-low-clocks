import Mathlib
import Collatz.Community.Ledger.SmallReach

/-!
# Exact certificates for the eight-bit sign-change cycle test (general chat msg de6fd161)

An eight-bit word with five ones is a natural number `n < 256` whose bit `i` (`Nat.testBit n i`)
is the parity of the `i`-th step (chronological order). Its offset is
`c(n) = ∑_{bit i set} 3^{#(set bits above i)} 2^i`, so that `256 T^8 x = 243 x + c(w)` on the
cylinder of `w` (with `T(2x+1) = 3x+2`).

* `card_words`: there are 56 such words.
* `offsets`: `c(A) = 421`, `c(B) = 1688`, `c(D) = 347` for `A = 10110110` (109),
  `B = 00011111` (248), `D = 11101001` (151).
* `census`: for words `u, v` and `a, b ≥ 1`, `c(v) = c(u) + 243 a + 256 b` holds only for
  `(u, v, a, b) = (A, B, 1, 4)`. This is the turn equation `c(v) - c(u) = P a + Q b`.
* `no_thirteen`: no two offsets differ by `13 (mod 243)` (`256 ≡ 13`), so an empty gap never feeds
  the distance `a = 1`.
* `small_reach129`: every `1 ≤ x ≤ 129` reaches 1 under `T`, the direct descent used for the
  all-zero-gaps case (`M ≤ 129`).

These are the finite inputs of the paper argument posted there; the counting and turn arguments
themselves are not formalized here.
-/

namespace CollatzConjecture.TurnCensus


open CollatzConjecture.SignedPrefixGate

/-- Number of set bits of `n` at positions `j ≤ i < 8`. -/
def pcFrom (n j : ℕ) : ℕ := ((List.range 8).filter (fun i => decide (j ≤ i) && n.testBit i)).length

/-- The offset of an eight-bit chronological word. -/
def cw (n : ℕ) : ℕ :=
  ((List.range 8).map fun i => if n.testBit i then 3 ^ pcFrom n (i + 1) * 2 ^ i else 0).sum

/-- The 56 eight-bit words with five ones. -/
def W5 : List ℕ := (List.range 256).filter fun n => pcFrom n 0 = 5

theorem card_words : W5.length = 56 := by decide +kernel

theorem offsets : cw 109 = 421 ∧ cw 248 = 1688 ∧ cw 151 = 347 ∧
    109 ∈ W5 ∧ 248 ∈ W5 ∧ 151 ∈ W5 := by decide +kernel

theorem cw_le : ∀ v ∈ W5, cw v ≤ 1688 := by decide +kernel

theorem census_bdd : ∀ u ∈ W5, ∀ v ∈ W5, ∀ a ∈ List.range 9, ∀ b ∈ List.range 8,
    1 ≤ a → 1 ≤ b → cw v = cw u + 243 * a + 256 * b → u = 109 ∧ v = 248 ∧ a = 1 ∧ b = 4 := by
  decide +kernel

theorem census {u v a b : ℕ} (hu : u ∈ W5) (hv : v ∈ W5) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : cw v = cw u + 243 * a + 256 * b) : u = 109 ∧ v = 248 ∧ a = 1 ∧ b = 4 := by
  have hc := cw_le v hv
  exact census_bdd u hu v hv a (List.mem_range.mpr (by omega)) b
    (List.mem_range.mpr (by omega)) ha hb h

theorem no_thirteen : ∀ u ∈ W5, ∀ v ∈ W5, (cw v + 2430 - cw u) % 243 ≠ 13 := by
  decide +kernel

theorem small_reach129 : ∀ x < 130, 1 ≤ x → ∃ t < 80, shortcutStep^[t] x = 1 := by
  decide +kernel

end CollatzConjecture.TurnCensus
