import Collatz.Community.Ledger.Row314D22AtCaller
import Collatz.Community.Ledger.Row314CircuitFrontier

/-!
Row 22 (D22 chart, `Row314D22AtCaller.index u`) registered in the circuit frontier:
every row-22 index is `Row314CircuitPayments.Covered` at the Buyer weight, hence never
`Row314CircuitFrontier.Outstanding`, and the frontier's height-two callback may assume
`¬ Row314D22AtCaller.Cut h`.
-/

namespace CollatzConjecture.Row314CircuitRow22

open ThreeHeightSixGateCertificates (value)
open Row314TariffBottom (parent Goal)
open Row314BuyerFootprints (weight)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OrientedTransfers (Available Sources)
open Row314TransferComponents (Representative)
open Row314D22AtCaller (chart chart_valid index caller_eq)
open Row314D22Shield (b e)
open Row314CircuitPayments (Receipt)
open private c c_ready c_cheap e_ready e_cheap from Collatz.Community.Ledger.Row314D22AtCaller

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem covered (L u : ℕ) : Row314CircuitPayments.Covered L (index u) := by
  have spend (i : Fin 4) : Available L (parent (index u)) (value (c i) u) := by
    obtain ⟨pos,phase⟩ := c_ready i u
    refine .smaller pos phase ?_
    change Row314MiddleRaise.weight (Row314BuyerFootprints.Allowed L) L (value (c i) u) <
      Row314MiddleRaise.weight (Row314BuyerFootprints.Allowed L) L (parent (index u))
    rw [caller_eq]
    exact c_cheap _ _ _ _
  have last : Available L (parent (index u)) (e u) := by
    obtain ⟨pos,phase⟩ := e_ready u
    refine .smaller pos phase ?_
    change Row314MiddleRaise.weight (Row314BuyerFootprints.Allowed L) L (e u) <
      Row314MiddleRaise.weight (Row314BuyerFootprints.Allowed L) L (parent (index u))
    rw [caller_eq]
    exact e_cheap _ _ _
  have path : Receipt L (parent (index u))
      (b u :: [value (c 0) u, value (c 1) u, value (c 2) u, value (c 3) u, e u]) :=
    Receipt.chart chart_valid u
  rw [←caller_eq u] at path
  have turn : (parent (index u) :: [value (c 0) u, value (c 1) u, value (c 2) u, value (c 3) u, e u]).Perm
      ([value (c 0) u, value (c 1) u, value (c 2) u, value (c 3) u, e u] ++ [parent (index u)]) :=
    (List.perm_middle (a := parent (index u)) (l₁ := [value (c 0) u, value (c 1) u, value (c 2) u,
      value (c 3) u, e u]) (l₂ := [])).symm.trans (by simp)
  have ordered := Receipt.perm turn path
  exact .spend last (.spend (spend 3) (.spend (spend 2) (.spend (spend 1) (.spend (spend 0) ordered))))

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ) :
    Goal (weight L) P (index u) :=
  Row314CircuitPayments.covered_pay inv (covered L u)

theorem removed (L u : ℕ) : ¬ Row314CircuitFrontier.Outstanding L (index u) :=
  fun h => h.1 (covered L u)

theorem index_mod (u : ℕ) : index u % 8 = 7 := by
  unfold index; omega

theorem cut_not_outstanding {L h : ℕ} (cut : Row314D22AtCaller.Cut h) :
    ¬ Row314CircuitFrontier.Outstanding L h := by
  obtain ⟨u, rfl⟩ := cut
  exact removed L u

/-- The circuit frontier's height-two callback with the whole row-22 family removed. -/
def HeightTwo (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%8=7 → Sources L h → Row314BuyerTransfers.Guard L h → Representative L (parent h) →
    ¬Row314H2Port.Replayed h → ¬Row314Cell28FloorCover.Covered h → ¬Row314D22AtCaller.Cut h →
    Row314CircuitFrontier.Outstanding L h → Goal (weight L) P h

theorem height_two_iff (L : ℕ) (P : ℕ → Prop) :
    Row314CircuitFrontier.HeightTwo L P ↔ HeightTwo L P := by
  constructor
  · intro two h five s g r p c _ o
    exact two h five s g r p c o
  · intro two h five s g r p c o
    by_cases cut : Row314D22AtCaller.Cut h
    · exact absurd o (cut_not_outstanding cut)
    exact two h five s g r p c cut o

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314CircuitFrontier.HeightOne L ReachesOne ∧ HeightTwo L ReachesOne := by
  rw [Row314CircuitFrontier.open_steps_iff_remaining big, height_two_iff]

theorem collatz_of_remaining {L : ℕ} (big : 2^77<L)
    (one : Row314CircuitFrontier.HeightOne L ReachesOne) (two : HeightTwo L ReachesOne) :
    ∀ n : ℕ, 0<n → ∃ m, collatzStep^[m] n = 1 :=
  Row314CircuitFrontier.collatz_of_remaining big one ((height_two_iff L _).2 two)

#print axioms covered
#print axioms paid
#print axioms removed
#print axioms open_steps_iff_remaining
#print axioms collatz_of_remaining
end CollatzConjecture.Row314CircuitRow22
