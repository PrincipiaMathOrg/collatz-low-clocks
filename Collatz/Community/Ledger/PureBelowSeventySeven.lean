import Collatz.Community.Ledger.PureQuarterExtraRows

namespace CollatzConjecture.PureBelowSeventySeven
open TriplingNineStackedThree
open Zero81HeightThreeCells (Cell b db B C)
open private Valid both power from Collatz.Community.Ledger.PureQuarterExtraRows

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def first : Cell :=
  ⟨10209759374, 10460353203, 75457345627, 77309411328, 31, 4, 32, 5,
    true, 3642166347, 10460353203⟩

def second : Cell :=
  ⟨9178232393, 10460353203, 67833631387, 77309411328, 31, 4, 32, 5,
    true, 8299183830, 10460353203⟩

private theorem first_valid : Valid first := by decide +kernel
private theorem second_valid : Valid second := by decide +kernel

def Paid (w : Cell) (u : ℕ) : Prop :=
  let x := (2 : ℕ)^(812+66*(w.first+w.period*u))-12
  ∃ n, x = B w n ∧ 0 < C w n ∧ 77*C w n < x ∧
    ∀ {P : ℕ → Prop}, (∀ y, P y ↔ P (shortcutStep y)) →
      (TriplingAgreementBelowWith EvenCoverActualParent.W P x → (P x ↔ P (9*x-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P x → (P x ↔ P (9*x-1)))

private theorem paid {w : Cell} (ok : Valid w) (base : 77*w.c+1 ≤ b w)
    (slope : 77*w.dc ≤ db w) (u : ℕ) : Paid w u := by
  obtain ⟨n,hn⟩ := power ok u
  have e : (2:ℕ)^(812+66*(w.first+w.period*u))-12=B w n := by omega
  have positive : 0<C w n :=
    lt_of_lt_of_le ok.2.1 (Nat.le_add_right _ _)
  have eqn : 77*C w n+1=(77*w.c+1)+(77*w.dc)*n := by unfold C; ring
  have small : 77*C w n+1≤B w n := by
    rw [eqn]
    exact Nat.add_le_add base (Nat.mul_le_mul_right n slope)
  unfold Paid
  dsimp only
  rw [e]
  refine ⟨n,rfl,positive,by omega,?_⟩
  intro P inv
  exact both ok n inv

theorem first_pure (u : ℕ) : Paid first u :=
  paid first_valid (by decide +kernel) (by decide +kernel) u

theorem second_pure (u : ℕ) : Paid second u :=
  paid second_valid (by decide +kernel) (by decide +kernel) u

#print axioms first_pure
#print axioms second_pure
end CollatzConjecture.PureBelowSeventySeven
