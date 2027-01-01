import Collatz.Community.Ledger.Cell28FloorPaidRaise

/-!
# Crossed-transfer disjunct for `Row314CommonRank.Paid` and the 19 crossed cell-28 rows

Extends `Row314CommonRank.Paid` with the symmetric crossed-transfer disjunct
`Crossed W h`:
`∃ c, 0 < c ∧ c % 9 = 1 ∧ W c < W (parent h) ∧ Meets (parent h) (9 * c - 1) ∧ Meets (9 * parent h - 1) c`.

We prove:
- `pay_crossed` and `pay`: any shortcut-invariant predicate `P` satisfying
  `TriplingAgreementBelowWith W P (parent h)` satisfies `Q P (parent h)` whenever
  `PaidCrossed W h` holds (using `(below c cp cr lt).symm` along the same `meet_labels` chain).
- `frontier_iff`, `sparse_iff`, `open_steps_iff_sparseCrossed`, and
  `middle_open_steps_iff_remainingCrossed`: replacing `¬Paid W h` by `¬PaidCrossed W h`
  preserves the exact equivalence with Collatz (`NoNontrivialCycle ∧ NoDivergentOrbit`)
  at every `Row314TariffBottom` rank, in particular `Row314MiddleFootprints.weight L`.
- `crossed_row`, `paid_crossed`, `paid_all_rows`, `middle_paid_crossed`,
  `middle_paid_all_rows`, `side_paid_crossed`: all 19 crossed rows (`ordinary = false`) —
  and hence all 29 rows of `Cell28FloorTable.row` together with `Cell28SideEntrant` —
  satisfy `PaidCrossed (Row314MiddleRaise.weight E L)` for every promotion set `E`
  (in particular `Row314MiddleFootprints.weight L` and `Row314BuyerFootprints.weight L`).
-/

namespace CollatzConjecture.Row314PaidCrossed

open ThreeLowPairRank (Q)
open Row314CommonRank (parent Guard Below Paid Frontier)
open Row314TariffBottom (Tight Goal Sparse)
open Cell28FloorTable (Row Accept buyer helper row accepted)
open Cell28FloorPaid (Ticket five_of parent_of ticket)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- A crossed two-arm transfer from `parent h` to a strictly cheaper ternary unit `c`:
the lower caller arm meets `9 * c - 1` and the upper caller arm meets `c`. -/
def Crossed (W : ℕ → ℕ) (h : ℕ) : Prop :=
  ∃ c, 0 < c ∧ c % 9 = 1 ∧ W c < W (parent h) ∧
    Row314SmallerTransfers.Meets (parent h) (9 * c - 1) ∧
    Row314SmallerTransfers.Meets (9 * parent h - 1) c

/-- `Row314CommonRank.Paid` extended with the crossed two-arm transfer disjunct. -/
def PaidCrossed (W : ℕ → ℕ) (h : ℕ) : Prop :=
  Paid W h ∨ Crossed W h

private theorem meet_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a b : ℕ} (m : Row314SmallerTransfers.Meets a b) : P a ↔ P b := by
  obtain ⟨i, j, e⟩ := m
  have label (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  exact (label i a).trans (e ▸ (label j b).symm)

/-- A crossed two-arm transfer discharges `Q P (parent h)` from `Below W P (parent h)`
by applying the below-hypothesis symmetrically at `c`. -/
theorem pay_crossed {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W h}
    (fund : Crossed W h) (below : Below W P (parent h)) : Q P (parent h) := by
  obtain ⟨c, cp, cr, lt, left, right⟩ := fund
  exact (meet_labels inv left).trans ((below c cp cr lt).symm.trans (meet_labels inv right).symm)

/-- Both straight (`Row314CommonRank.Paid`) and crossed transfers discharge `Q P (parent h)`. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W h}
    (fund : PaidCrossed W h) (below : Below W P (parent h)) : Q P (parent h) := by
  rcases fund with straight | crossed
  · exact Row314CommonRank.pay inv straight below
  · exact pay_crossed inv crossed below

/-- `Row314CommonRank.Frontier` tightened by removing `PaidCrossed` callers. -/
def FrontierCrossed (W : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → ¬PaidCrossed W h → Below W P (parent h) → Q P (parent h)

theorem frontier_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W} :
    Frontier W P ↔ FrontierCrossed W P := by
  constructor
  · intro all h guard notPC below
    exact all h guard (fun p => notPC (Or.inl p)) below
  · intro cases h guard notP below
    by_cases cr : Crossed W h
    · exact pay_crossed inv cr below
    · exact cases h guard (fun hpc => hpc.elim notP cr) below

/-- `Row314TariffBottom.Sparse` tightened by removing `PaidCrossed` callers. -/
def SparseCrossed (W : ℕ → ℕ) (F K Extra P : ℕ → Prop) : Prop :=
  ∀ h, Tight F K h → h % 32768 ≠ 20871 → ¬Row314CompSixCuts.Six h →
    ¬PaidCrossed W h → ¬Extra h → Goal W P h

theorem sparse_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W F K Extra} :
    Sparse W F K Extra P ↔ SparseCrossed W F K Extra P := by
  constructor
  · intro all h tight sp six notPC extra below
    exact all h tight sp six (fun p => notPC (Or.inl p)) extra below
  · intro cases h tight sp six notP extra below
    by_cases cr : Crossed W h
    · exact pay_crossed inv cr below
    · exact cases h tight sp six (fun hpc => hpc.elim notP cr) extra below

theorem collatz_iff_sparseCrossed {s fee F K Extra} {L : ℕ} (big : 2 ^ 77 < L)
    (tariff : Row314TariffBottom.Protected s fee)
    (purchases : Row314TariffBottom.Purchases (Row314TariffBottom.weight s fee L) F K Extra ReachesOne) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      SparseCrossed (Row314TariffBottom.weight s fee L) F K Extra ReachesOne :=
  (Row314TariffBottom.collatz_iff_sparse big tariff purchases).trans (sparse_iff invariant)

theorem open_steps_iff_sparseCrossed {s fee F K Extra} {L : ℕ} (big : 2 ^ 77 < L)
    (tariff : Row314TariffBottom.Protected s fee)
    (purchases : Row314TariffBottom.Purchases (Row314TariffBottom.weight s fee L) F K Extra ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      SparseCrossed (Row314TariffBottom.weight s fee L) F K Extra ReachesOne :=
  (Row314TariffBottom.open_steps_iff_sparse big tariff purchases).trans (sparse_iff invariant)

/-- Remaining obligations on `Row314MiddleFootprints.weight L` after removing `PaidCrossed`. -/
abbrev RemainingCrossed (L : ℕ) (P : ℕ → Prop) :=
  SparseCrossed (Row314MiddleFootprints.weight L)
    Row314TwoFamilyIndependentFootprints.Shield
    Row314MiddleFootprints.Kept
    Row314TwoFamilyIndependentFootprints.Checked P

theorem middle_collatz_iff_remainingCrossed {L : ℕ} (big : 2 ^ 77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ RemainingCrossed L ReachesOne :=
  (Row314MiddleFootprints.collatz_iff_remaining big).trans (sparse_iff invariant)

theorem middle_open_steps_iff_remainingCrossed {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingCrossed L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (sparse_iff invariant)

/-- Any accepted, ticketed crossed row (`r.ordinary = false`) of `Cell28FloorTable`
satisfies `Crossed` at `Row314MiddleRaise.weight E L` for every promotion set `E`. -/
theorem crossed_row (E : ℕ → Prop) (r : Row) (checked : Accept r) (tk : Ticket r)
    (crossed : r.ordinary = false) (L v : ℕ) :
    Crossed (Row314MiddleRaise.weight E L) ((buyer r v - 82) / 288) := by
  have e : parent ((buyer r v - 82) / 288) = buyer r v :=
    parent_of (five_of (r.start + r.step * v)).1
  obtain ⟨pos, five, _, _, _⟩ := Cell28FloorTable.geometry r checked v
  obtain ⟨x, y⟩ := Cell28FloorTable.contacts r checked v
  rw [crossed] at x y
  refine ⟨helper r v, pos, by omega, ?_, ?_, ?_⟩
  · rw [e]; exact Cell28FloorPaidRaise.cheaper E r checked tk L v
  · rw [e]; exact ⟨r.clock, 0, x⟩
  · rw [e]; exact ⟨r.clock, 0, y⟩

/-- All 19 crossed rows (`ordinary = false`) of `Cell28FloorTable.row` satisfy `Crossed`
at `Row314MiddleRaise.weight E L` for every promotion set `E`. -/
theorem crossed_table (E : ℕ → Prop) (i : Fin 29) (crossed : (row i).ordinary = false) (L v : ℕ) :
    Crossed (Row314MiddleRaise.weight E L) ((buyer (row i) v - 82) / 288) :=
  crossed_row E _ (accepted i) (ticket i) crossed L v

/-- All 19 crossed rows (`ordinary = false`) of `Cell28FloorTable.row` satisfy `PaidCrossed`
at `Row314MiddleRaise.weight E L` for every promotion set `E`. -/
theorem paid_crossed (E : ℕ → Prop) (i : Fin 29) (crossed : (row i).ordinary = false) (L v : ℕ) :
    PaidCrossed (Row314MiddleRaise.weight E L) ((buyer (row i) v - 82) / 288) :=
  Or.inr (crossed_table E i crossed L v)

/-- All 29 rows of `Cell28FloorTable.row` (10 straight + 19 crossed) satisfy `PaidCrossed`
at `Row314MiddleRaise.weight E L` for every promotion set `E`. -/
theorem paid_all_rows (E : ℕ → Prop) (i : Fin 29) (L v : ℕ) :
    PaidCrossed (Row314MiddleRaise.weight E L) ((buyer (row i) v - 82) / 288) := by
  cases ho : (row i).ordinary with
  | true => exact Or.inl (Cell28FloorPaidRaise.paid_straight E i ho L v)
  | false => exact Or.inr (crossed_table E i ho L v)

/-- The side-entrant class `Cell28SideEntrant` also satisfies `PaidCrossed` at every
`Row314MiddleRaise.weight E L`. -/
theorem side_paid_crossed (E : ℕ → Prop) (L v : ℕ) :
    PaidCrossed (Row314MiddleRaise.weight E L) ((Cell28SideEntrant.b v - 82) / 288) :=
  Or.inl (Cell28FloorPaidRaise.side_paid E L v)

/-- Specialization of `paid_crossed` to `Row314MiddleFootprints.weight L`. -/
theorem middle_paid_crossed (i : Fin 29) (crossed : (row i).ordinary = false) (L v : ℕ) :
    PaidCrossed (Row314MiddleFootprints.weight L) ((buyer (row i) v - 82) / 288) :=
  paid_crossed Row314MiddleFootprints.Allowed i crossed L v

/-- Specialization of `paid_all_rows` (all 29 rows) to `Row314MiddleFootprints.weight L`. -/
theorem middle_paid_all_rows (i : Fin 29) (L v : ℕ) :
    PaidCrossed (Row314MiddleFootprints.weight L) ((buyer (row i) v - 82) / 288) :=
  paid_all_rows Row314MiddleFootprints.Allowed i L v

/-- Exact census of `Cell28FloorTable.row`: 19 crossed rows (`ordinary = false`)
and 10 straight rows (`ordinary = true`). -/
theorem cell28_crossed_count :
    (Finset.univ.filter (fun i : Fin 29 => (row i).ordinary = false)).card = 19 := by
  decide

theorem cell28_straight_count :
    (Finset.univ.filter (fun i : Fin 29 => (row i).ordinary = true)).card = 10 := by
  decide

#print axioms pay_crossed
#print axioms pay
#print axioms frontier_iff
#print axioms sparse_iff
#print axioms collatz_iff_sparseCrossed
#print axioms open_steps_iff_sparseCrossed
#print axioms middle_collatz_iff_remainingCrossed
#print axioms middle_open_steps_iff_remainingCrossed
#print axioms crossed_row
#print axioms crossed_table
#print axioms paid_crossed
#print axioms paid_all_rows
#print axioms side_paid_crossed
#print axioms middle_paid_crossed
#print axioms middle_paid_all_rows
#print axioms cell28_crossed_count
#print axioms cell28_straight_count

end CollatzConjecture.Row314PaidCrossed
