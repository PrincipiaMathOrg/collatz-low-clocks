import Collatz.Community.Ledger.PureGradeNineteen
import Collatz.Community.Ledger.Zero81LiveClasses
import Collatz.Community.Ledger.PureCurrentRemainingRay

/-! Attach both 19-step pure-grade reversals (`PureGradeNineteen`, findings
note `n-7be6498190`) to payment at the original and successor wallets, and
remove the two full `j`-cylinders from the row-224 premise of
`PureCurrentResidualRank.criterion`.

For `side = true`, `j = 252552 + 531441 * n`, `B = 244 + 576 * j`,
`C = 143512219 + 301989888 * n`; for `side = false`,
`j = 382719 + 531441 * n`, `C = 217479259 + 301989888 * n`.
In each case `T^[19] C = 9 * B - 1` and `T^[19] (9 * C - 1) = B`
(`PureGradeNineteen.reverse`), `C < B`, `C % 9 = 1`, and
`C % 9216 = 667` resp. `91`, so `C` is safe
(`Zero81LiveClasses.safe_of_residue` with `PureGradeNineteen.clean`) and
`ThreeHeightSixRank.W C = 81 * C < 81 * B ≤ ThreeHeightSixRank.W B`.
One ordinary `Below` application at `B` therefore pays the comparison,
with zero extra helper hypotheses. This serves the row-224 premise of
`PureCurrentResidualRank.criterion` only; it discharges neither
row-314 callback. -/

namespace CollatzConjecture.PureGradeNineteenPayment

open Zero81HeightThreeCells (B C physical)
open PureGradeNineteen (entry checked clean reverse lift later index)

/-- The donor in each cylinder is safe at the successor rank. -/
theorem safe_side (side : Bool) (n : ℕ) :
    Zero81RankPurchases.Safe (C (entry side) n) :=
  Zero81LiveClasses.safe_of_residue _ (clean side n)

/-- Successor price of the donor: `81 * C`. -/
theorem price_side (side : Bool) (n : ℕ) :
    ThreeHeightSixRank.W (C (entry side) n) = 81 * C (entry side) n := by
  apply Zero81RankPurchases.successorPrice _ _ (safe_side side n)
  cases side <;> simp only [entry, Bool.false_eq_true, ite_true, ite_false, C] <;> omega

/-- Payment at the successor wallet `ThreeHeightSixRank.W`, from one
ordinary `Below` application at `B`. -/
theorem pay_successor (side : Bool) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B (entry side) n)) :
    P (B (entry side) n) ↔ P (9 * B (entry side) n - 1) := by
  obtain ⟨pos, small, unit, _, _⟩ := PureGradeReversal.values (checked side) n
  apply PureGradeReversal.transfer (checked side) inv n
  apply below _ pos unit
  rw [price_side side n]
  have bot : TriplingNineStackedThree.Bottom (B (entry side) n) :=
    Or.inl (by rw [physical]; omega)
  exact (Nat.mul_lt_mul_of_pos_left small (by decide : 0 < 81)).trans_le
    (Zero81RankPurchases.floor _ bot)

/-- Payment at the original wallet, where normal points cost `81000 * x`. -/
theorem pay_original (side : Bool) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B (entry side) n)) :
    P (B (entry side) n) ↔ P (9 * B (entry side) n - 1) := by
  obtain ⟨pos, small, unit, dc, bc⟩ := PureGradeReversal.values (checked side) n
  apply PureGradeReversal.transfer (checked side) inv n
  apply below _ pos unit
  rw [MersenneAdjacentPrice.exact_fee dc, MersenneAdjacentPrice.exact_fee bc]
  exact Nat.mul_lt_mul_of_pos_left small (by decide)

/-- The two `j`-cylinders, as row indices `k = 2 * j` in the
`244 + 288 * k` parametrisation of the row-224 premise. -/
def InCylinder (k : ℕ) : Prop :=
  ∃ side n, k = 2 * ((entry side).k + (entry side).stride * n)

theorem inCylinder_true (n : ℕ) : InCylinder (2 * (252552 + 531441 * n)) :=
  ⟨true, n, rfl⟩

theorem inCylinder_false (n : ℕ) : InCylinder (2 * (382719 + 531441 * n)) :=
  ⟨false, n, rfl⟩

/-- Payment in the explicit `B = 244 + 576 * j` form. -/
theorem pay_j (side : Bool) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P
      (244 + 576 * ((entry side).k + (entry side).stride * n))) :
    P (244 + 576 * ((entry side).k + (entry side).stride * n)) ↔
      P (9 * (244 + 576 * ((entry side).k + (entry side).stride * n)) - 1) := by
  rw [← physical] at below ⊢
  exact pay_successor side n inv below

/-- The unbounded physical specializations: at every grade
`t = 188273 + 531441 * u` resp. `t = 68555 + 531441 * u`, the pure parent
`2 ^ (812 + 66 * t) - 12` lies in the corresponding cylinder and is paid
from one `Below` application there. -/
theorem physical_pay (side : Bool) (u : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∃ n, 2 ^ (812 + 66 * index side u) - 12 = B (entry side) n ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P
          (2 ^ (812 + 66 * index side u) - 12) →
        (P (2 ^ (812 + 66 * index side u) - 12) ↔
          P (9 * (2 ^ (812 + 66 * index side u) - 12) - 1))) := by
  obtain ⟨n, hn⟩ := lift side u
  refine ⟨n, hn, ?_⟩
  exact fun below => hn.symm ▸ pay_successor side n inv (hn ▸ below)

/-- These grades are outside the 192-grade book and both guards' prior
covered sets, by `PureCurrentRemainingRay.unlisted`. -/
theorem physical_unlisted (side : Bool) (u : ℕ) :
    (¬2^8 ∣ 56 + 72 * (2 * PureCurrentIndices.centre (index side u))) ∧
      ¬HeightThreeResidualRank.covered (2 * PureCurrentIndices.centre (index side u)) ∧
      ¬PureCurrentResidualRank.covered (2 * PureCurrentIndices.centre (index side u)) := by
  apply PureCurrentRemainingRay.unlisted
  intro v
  have big := later side u
  fin_cases v <;> simp [PureCurrentSeedBook.cases] <;> omega

/-- The two-mask remaining theorem with both 19-step cylinders removed
from its row-224 premise. The other two clauses are unchanged. -/
theorem criterion {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k, ¬2^8 ∣ 56 + 72 * k → ¬HeightThreeResidualRank.covered k →
        ¬PureCurrentResidualRank.covered k → ¬InCylinder k →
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
  rw [PureCurrentResidualRank.criterion inv]
  constructor
  · rintro ⟨row, rest⟩
    exact ⟨fun k a b c _ => row k a b c, rest⟩
  · rintro ⟨row, rest⟩
    refine ⟨?_, rest⟩
    intro k a b c below
    by_cases cyl : InCylinder k
    · obtain ⟨side, n, rfl⟩ := cyl
      have e : 244 + 288 * (2 * ((entry side).k + (entry side).stride * n)) =
          B (entry side) n := by rw [physical]; ring
      rw [e] at below ⊢
      exact pay_successor side n inv below
    · exact row k a b c cyl below

#print axioms price_side
#print axioms pay_successor
#print axioms pay_original
#print axioms physical_pay
#print axioms physical_unlisted
#print axioms criterion

end CollatzConjecture.PureGradeNineteenPayment
