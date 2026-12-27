import Collatz.Community.Ledger.PureGradeReversal
import Collatz.Community.Ledger.MersenneAdjacentPrice

/-! Land the `t ≡ 8 (mod 9)` period-`1594323 = 3^13` two-clock pure-grade
Cell found in findings note `n-70a47e53fe`.

For every `n`, with `j = 458718 + 1594323 * n`,
`B = 264221812 + 918330048 * n = 244 + 576 * j` and donor
`C = 173776987 + 603979776 * n`, the opposite-arm contacts are
`T^[24] C = T^[4] (9 * B - 1)` and `T^[23] (9 * C - 1) = T^[3] B`,
`0 < C < B`, `C % 1152 = 91`, and at the original wallet
`EvenCoverActualParent.W C = 81000 * C < 81000 * B = EvenCoverActualParent.W B`
by `MersenneAdjacentPrice.exact_fee` on the normal points `C` and `B`.
The physical parent `2 ^ (812 + 66 * t) - 12` lies in this progression for
every `t = 684854 + 1594323 * u`, and `684854 % 9 = 8`.

This serves the row-224 clause of `PureCurrentResidualRank.criterion` on the
earlier common rank toward `noDivergentOrbit` and `noNontrivialCycle`; it
discharges neither live row-314 callback. No successor-rank price is claimed. -/

namespace CollatzConjecture.PureGradeT8Reversal

open Zero81HeightThreeCells (Cell B C)
open PureGradeReversal (good)

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

/-- The two-clock Cell of note `n-70a47e53fe`:
`k = 458718`, `stride = period = 1594323`, `c = 173776987`,
`dc = 603979776`, `l = 24`, `lp = 4`, `h = 23`, `hp = 3`,
`flipped = true`, `first = 684854`. -/
def cell : Cell :=
  ⟨458718, 1594323, 173776987, 603979776, 24, 4, 23, 3, true, 684854, 1594323⟩

/-- The Cell passes the exact `PureGradeReversal.good` check. -/
theorem checked : good cell = true := by decide +kernel

theorem B_eq (n : ℕ) : B cell n = 264221812 + 918330048 * n := by
  unfold B Zero81HeightThreeCells.b Zero81HeightThreeCells.db cell
  ring

theorem C_eq (n : ℕ) : C cell n = 173776987 + 603979776 * n := rfl

/-- Explicit values: positivity, strict descent of the donor, residues, and
normality of both points. -/
theorem values (n : ℕ) :
    0 < 173776987 + 603979776 * n ∧
    173776987 + 603979776 * n < 264221812 + 918330048 * n ∧
    (173776987 + 603979776 * n) % 1152 = 91 ∧
    (173776987 + 603979776 * n) % 9 = 1 ∧
    MersenneFiveWords.normal (173776987 + 603979776 * n) ∧
    MersenneFiveWords.normal (264221812 + 918330048 * n) := by
  obtain ⟨pos, small, unit, cnorm, bnorm⟩ := PureGradeReversal.values checked n
  rw [C_eq] at pos unit cnorm
  rw [B_eq, C_eq] at small
  rw [B_eq] at bnorm
  refine ⟨pos, small, by omega, unit, cnorm, bnorm⟩

/-- The two-clock opposite-arm contacts, for every `n`. -/
theorem contacts (n : ℕ) :
    shortcutStep^[24] (173776987 + 603979776 * n) =
      shortcutStep^[4] (9 * (264221812 + 918330048 * n) - 1) ∧
    shortcutStep^[23] (9 * (173776987 + 603979776 * n) - 1) =
      shortcutStep^[3] (264221812 + 918330048 * n) := by
  obtain ⟨lo, hi⟩ := PureGradeReversal.contacts checked n
  rw [B_eq, C_eq] at lo hi
  exact ⟨lo, hi⟩

/-- Original price: both points are normal, so each costs `81000` times
itself, and the donor is strictly cheaper. -/
theorem price (n : ℕ) :
    EvenCoverActualParent.W (173776987 + 603979776 * n) =
        81000 * (173776987 + 603979776 * n) ∧
    EvenCoverActualParent.W (264221812 + 918330048 * n) =
        81000 * (264221812 + 918330048 * n) ∧
    EvenCoverActualParent.W (173776987 + 603979776 * n) <
      EvenCoverActualParent.W (264221812 + 918330048 * n) := by
  obtain ⟨-, small, -, -, cnorm, bnorm⟩ := values n
  have hc := MersenneAdjacentPrice.exact_fee cnorm
  have hb := MersenneAdjacentPrice.exact_fee bnorm
  exact ⟨hc, hb, by rw [hc, hb]; exact Nat.mul_lt_mul_of_pos_left small (by decide)⟩

/-- Payment at the original wallet from one ordinary `Below` application
at `B`, via `PureGradeReversal.transfer`. -/
theorem pay_original (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P
      (264221812 + 918330048 * n)) :
    P (264221812 + 918330048 * n) ↔
      P (9 * (264221812 + 918330048 * n) - 1) := by
  obtain ⟨pos, small, unit, cnorm, bnorm⟩ := PureGradeReversal.values checked n
  rw [← B_eq n] at below ⊢
  apply PureGradeReversal.transfer checked inv n
  apply below _ pos unit
  rw [MersenneAdjacentPrice.exact_fee cnorm, MersenneAdjacentPrice.exact_fee bnorm]
  exact Nat.mul_lt_mul_of_pos_left small (by decide)

/-- Physical occurrence: for every `u`, the pure parent at grade
`t = 684854 + 1594323 * u` (so `t % 9 = 8`) lies in this progression. -/
theorem physical (u : ℕ) :
    (684854 + 1594323 * u) % 9 = 8 ∧
    ∃ n, 2 ^ (812 + 66 * (684854 + 1594323 * u)) - 12 =
      264221812 + 918330048 * n := by
  obtain ⟨n, hn⟩ := PureGradeReversal.power checked u
  refine ⟨by omega, n, ?_⟩
  have hcell : cell.first + cell.period * u = 684854 + 1594323 * u := rfl
  rw [hcell, B_eq] at hn
  omega

#print axioms checked
#print axioms values
#print axioms contacts
#print axioms price
#print axioms pay_original
#print axioms physical

end CollatzConjecture.PureGradeT8Reversal
