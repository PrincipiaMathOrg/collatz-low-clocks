import Collatz.Community.Ledger.PureGradeResidual
import Collatz.Community.Ledger.Zero81LiveClasses

/-! Affordability bridge for the larger pure-grade reversal book
(findings note `n-7be6498190`): the book has 2469 pairwise disjoint
`t0 mod d` classes with 813917531 positions at period 68630377364883,
of which the 1481 rows with `C0 % 9216 ≠ 1819` and `dC % 9216 = 0`
are claimed to pay every cofactor on `ThreeHeightSixRank.W`, covering
731410667 positions.

The generic payment (`PureGradePayment.successor`) and the
`Removed`-excluding remaining theorem (`PureGradeResidual.criterion`)
are already landed. This module supplies the missing row-wise bridge:
for any `Cell w` with `PureGradeReversal.good w = true`,
`w.c % 9216 ≠ 1819` and `w.dc % 9216 = 0`, the donor residue mod 9216
is constant in the cofactor `n`, so `Zero81LiveClasses.safe_of_residue`
gives `Safe (C w n)` for *every* `n`; hence every `B w n` is
`Removed`, every physical grade `t = w.first + w.period * u` is
`Removed`, and the row-224 premise of the remaining theorem may
exclude exactly such book rows.

The 2469-row table itself is not landed in the ledger, so the
2469/1481 counts and the pair separation of the classes are not
rechecked here; this module applies to each claimed row once its data
is supplied. It serves the row-224 clause of
`PureCurrentResidualRank.criterion` only and discharges neither
row-314 callback. -/

namespace CollatzConjecture.PureGradeBookAffordability

open Zero81HeightThreeCells (Cell B C physical)
open PureGradeReversal (good)
open PureGradePayment (Removed)

/-- A book row: a good reversal cell whose donor residue avoids the
marked address `1819 mod 9216` at every cofactor. -/
def BookRow (x : ℕ) : Prop :=
  ∃ w n, good w = true ∧ w.c % 9216 ≠ 1819 ∧ w.dc % 9216 = 0 ∧ x = B w n

/-- The donor of a book row is safe at the successor rank for every
cofactor: its residue mod 9216 does not move. -/
theorem safe_of_book_row {w : Cell} (hc : w.c % 9216 ≠ 1819)
    (hdc : w.dc % 9216 = 0) (n : ℕ) :
    Zero81RankPurchases.Safe (C w n) := by
  apply Zero81LiveClasses.safe_of_residue
  have ds : (w.dc * n) % 9216 = 0 := by rw [Nat.mul_mod, hdc]; simp
  have rr : (C w n) % 9216 = w.c % 9216 := by
    unfold C; rw [Nat.add_mod, ds]; simp
  rw [rr]; exact hc

/-- Every cofactor of a book row is removed at the successor rank. -/
theorem removed_of_book_row {w : Cell} (ok : good w = true)
    (hc : w.c % 9216 ≠ 1819) (hdc : w.dc % 9216 = 0) (n : ℕ) :
    Removed (B w n) :=
  ⟨w, n, ok, rfl, safe_of_book_row hc hdc n⟩

/-- The same in the explicit `B = 244 + 576 * j` form. -/
theorem removed_j {w : Cell} (ok : good w = true)
    (hc : w.c % 9216 ≠ 1819) (hdc : w.dc % 9216 = 0) (n : ℕ) :
    Removed (244 + 576 * (w.k + w.stride * n)) := by
  rw [← physical]
  exact removed_of_book_row ok hc hdc n

/-- Payment for a book row at the successor wallet, from one ordinary
`Below` application at `B w n`, with zero extra helper hypotheses. -/
theorem pay_book_row {w : Cell} (ok : good w = true)
    (hc : w.c % 9216 ≠ 1819) (hdc : w.dc % 9216 = 0) (n : ℕ)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B w n)) :
    P (B w n) ↔ P (9 * B w n - 1) :=
  PureGradePayment.successor ok inv n (safe_of_book_row hc hdc n) below

/-- Every physical grade of a book row is removed: at
`t = w.first + w.period * u` the pure parent `2 ^ (812 + 66 * t) - 12`
lies in the row and is `Removed`. -/
theorem physical_removed {w : Cell} (ok : good w = true)
    (hc : w.c % 9216 ≠ 1819) (hdc : w.dc % 9216 = 0) (u : ℕ) :
    ∃ n, 2 ^ (812 + 66 * (w.first + w.period * u)) - 12 = B w n ∧
      Removed (2 ^ (812 + 66 * (w.first + w.period * u)) - 12) := by
  obtain ⟨n, hn⟩ := PureGradeReversal.power ok u
  have e : 2 ^ (812 + 66 * (w.first + w.period * u)) - 12 = B w n := by omega
  exact ⟨n, e, e.symm ▸ removed_of_book_row ok hc hdc n⟩

/-- Book rows are removed. -/
theorem removed_of_bookRow {x : ℕ} (h : BookRow x) : Removed x := by
  obtain ⟨w, n, ok, hc, hdc, rfl⟩ := h
  exact removed_of_book_row ok hc hdc n

/-- The remaining theorem with book rows excluded from its row-224
premise. The other two clauses are unchanged. -/
theorem criterion {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k, ¬2^8 ∣ 56 + 72 * k → ¬HeightThreeResidualRank.covered k →
        ¬PureCurrentResidualRank.covered k → ¬BookRow (244 + 288 * k) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
    (∀ i, ¬2^6 ∣ 272 + 432 * i → i % 576 ≠ 76 →
        ¬ThreeHeightFourNineRank.Nine (91 + 144 * i) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
    (∀ h, ¬ (2^6 ∣ 46 + 162 * h ∨ 2^7 ∣ 56 + 216 * h ∨
        ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
          (3 ^ (g + 8) * w) % 32 = 19) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  rw [PureGradeResidual.criterion inv]
  constructor
  · rintro ⟨row, rest⟩
    refine ⟨?_, rest⟩
    intro k a b c _ below
    by_cases paid : Removed (244 + 288 * k)
    · obtain ⟨w, n, ok, e, safe⟩ := paid
      rw [e] at below ⊢
      exact PureGradePayment.successor ok inv n safe below
    · exact row k a b c paid below
  · rintro ⟨row, rest⟩
    exact ⟨fun k a b c d => row k a b c (fun h => d (removed_of_bookRow h)), rest⟩

#print axioms safe_of_book_row
#print axioms removed_of_book_row
#print axioms removed_j
#print axioms pay_book_row
#print axioms physical_removed
#print axioms removed_of_bookRow
#print axioms criterion

end CollatzConjecture.PureGradeBookAffordability
