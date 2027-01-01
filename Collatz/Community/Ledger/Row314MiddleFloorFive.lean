import Collatz.Community.Ledger.Row314MiddleLast

/-!
The crossed Middle-weight callback on the H2 cells (`13 ≤ v.val`, guard `Kept (B v q)`, at the
original `Row314MiddleFootprints.weight L`) reduces, given the last cell-15 payment
`Row314MiddleLast.LastPay L P`, to the same callback on the five Floor cells 18, 20, 28, 31, 34,
restricted to their exact Kept classes (`Row314CrossedH2All.crossed_not_kept_off_v`).

* Floor cells off their classes are not Kept (`Row314CrossedH2All`), so the guard is vacuous there.
* The last cell-15 class `q ≡ 699858423 (mod 967458816)` is paid by `LastPay`.
* Every other H2 cell and class is paid by `Row314MiddleLast.paid_elsewhere`.

The Kept guard and the Below hypothesis at the original weight are kept unchanged.
-/

namespace CollatzConjecture.Row314MiddleFloorFive
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (Kept weight)
open Original54Crossed (B)
open Row314MiddleLast (LastPay FloorCell Last paid_elsewhere)
open Row314CrossedH2Kept

/-- The original crossed Middle-weight callback on the H2 cells, with its Kept guard. -/
def Callback (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ v : Fin 36, ∀ q : ℕ, 13 ≤ v.val → Kept (B v q) →
    TriplingAgreementBelowWith (weight L) P (B v q) → Q P (B v q)

/-- The exact Kept classes of the five Floor cells (from `Row314CrossedH2All`). -/
def FloorClass (v : Fin 36) (q : ℕ) : Prop :=
  (v=18 ∧ (q % 1594323 = 11657 % 1594323 ∨ q % 43046721 = 23408300 % 43046721 ∨ q % 129140163 = 36223310 % 129140163 ∨ q % 129140163 = 100724060 % 129140163 ∨ q % 1162261467 = 270514046 % 1162261467)) ∨
  (v=20 ∧ (q % 1594323 = 613428 % 1594323 ∨ q % 43046721 = 37528350 % 43046721 ∨ q % 129140163 = 8681838 % 129140163 ∨ q % 129140163 = 36111579 % 129140163 ∨ q % 1162261467 = 486313134 % 1162261467)) ∨
  (v=28 ∧ (q % 1594323 = 1303838 % 1594323 ∨ q % 43046721 = 16143731 % 43046721 ∨ q % 129140163 = 44544149 % 129140163 ∨ q % 129140163 = 99403631 % 129140163 ∨ q % 1162261467 = 354105926 % 1162261467)) ∨
  (v=31 ∧ (q % 1594323 = 1337211 % 1594323 ∨ q % 43046721 = 30774267 % 43046721 ∨ q % 129140163 = 51152652 % 129140163 ∨ q % 129140163 = 128837448 % 129140163 ∨ q % 1162261467 = 797369382 % 1162261467)) ∨
  (v=34 ∧ (q % 1594323 = 700621 % 1594323 ∨ q % 43046721 = 20814469 % 43046721 ∨ q % 129140163 = 101240827 % 129140163 ∨ q % 129140163 = 120662026 % 129140163 ∨ q % 1162261467 = 998065906 % 1162261467))

/-- The same callback, only on the five Floor cells and their exact classes. -/
def FloorCallback (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ v : Fin 36, ∀ q : ℕ, FloorClass v q → Kept (B v q) →
    TriplingAgreementBelowWith (weight L) P (B v q) → Q P (B v q)

theorem floorClass_cell {v : Fin 36} {q : ℕ} (h : FloorClass v q) : FloorCell v := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem floorCell_h2 {v : Fin 36} (h : FloorCell v) : 13 ≤ v.val := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

/-- On a Floor cell, a Kept caller lies in the exact class. -/
theorem kept_class {v : Fin 36} {q : ℕ} (cell : FloorCell v) (kept : Kept (B v q)) :
    FloorClass v q := by
  by_contra cls
  rcases cell with rfl|rfl|rfl|rfl|rfl
  · exact crossed_not_kept_off_18 q (fun c => cls (Or.inl ⟨rfl,c⟩)) kept
  · exact crossed_not_kept_off_20 q (fun c => cls (Or.inr (Or.inl ⟨rfl,c⟩))) kept
  · exact crossed_not_kept_off_28 q (fun c => cls (Or.inr (Or.inr (Or.inl ⟨rfl,c⟩)))) kept
  · exact crossed_not_kept_off_31 q (fun c => cls (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c⟩))))) kept
  · exact crossed_not_kept_off_34 q (fun c => cls (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,c⟩)))))) kept

/-- Given the last cell-15 payment, the crossed Middle callback is exactly its five Floor cells. -/
theorem callback_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (last : LastPay L P) : Callback L P ↔ FloorCallback L P := by
  constructor
  · intro h v q cls kept below
    exact h v q (floorCell_h2 (floorClass_cell cls)) kept below
  · intro h v q hv kept below
    by_cases cell : FloorCell v
    · exact h v q (kept_class cell kept) kept below
    by_cases a : Last v q
    · obtain ⟨rfl,ha⟩ := a
      rw [show q=699858423+967458816*(q/967458816) by omega] at below ⊢
      exact last _ below
    · exact paid_elsewhere inv L v q hv cell a below

#print axioms callback_iff
end CollatzConjecture.Row314MiddleFloorFive
