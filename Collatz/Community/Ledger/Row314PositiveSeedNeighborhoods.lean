import Collatz.Community.Ledger.Row314SeedLapDescent
import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314DenseFloorPayments

namespace CollatzConjecture.Row314PositiveSeedNeighborhoods

open Function
open Row314CommonRank (parent Paid Below)
open Row314MiddleRaise (price weight)
open Row314SeedLapDescent (buyer helper)
open ThreeGradeLadder (oddc)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open private forms count_blocks run_blocks from Collatz.Community.Ledger.Row314SeedLapDescent

set_option exponentiation.threshold 10000
set_option maxRecDepth 25000

def Family (a : ℕ) : Prop := a%2=0 ∨ a%8=7
def OnCycle (x : ℕ) : Prop := x=1 ∨ x=2
def Ready (a j : ℕ) : Prop :=
  OnCycle (shortcutStep^[j] (parent a)) ∧ OnCycle (shortcutStep^[j] (9*parent a-1))

instance (a j : ℕ) : Decidable (Ready a j) := by unfold Ready OnCycle; infer_instance

private theorem loop_of_cycle {b j : ℕ} (ready : OnCycle (shortcutStep^[j] b)) :
    Row314SeedContraction.Loop j 2 1 b := by
  unfold Row314SeedContraction.Loop
  rw [run_blocks,count_blocks]
  rcases ready with e|e <;> rw [e] <;> exact ⟨by decide,by rfl⟩

private theorem label {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j b : ℕ)
    (stop : OnCycle (shortcutStep^[j] b)) : P b ↔ P 1 := by
  have move (m : ℕ) : P b ↔ P (shortcutStep^[m] b) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  rcases stop with eq|eq
  · simpa only [eq] using move j
  · exact (show P b ↔ P 2 by simpa only [eq] using move j).trans
      (show P 2 ↔ P 1 from inv 2)

theorem centre {a j : ℕ} (ready : Ready a j) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) : Q P (parent a) :=
  (label inv j _ ready.1).trans (label inv j _ ready.2).symm

private theorem live_shift {a j : ℕ} (family : Family a) (hj : 3≤j) (t : ℕ) :
    Live (parent (a+2^j*t)) := by
  have dv : 8 ∣ 2^j := (show 2^3 ∣ 2^j from pow_dvd_pow 2 hj)
  obtain ⟨u,hu⟩ := dv
  rw [hu,Nat.mul_assoc]
  rcases family with even|five
  · exact Row314OwnOneTwinVariableClock.own1_live (by omega)
  · exact Row314CompFiveTwinAutomaton.comp5_live (by omega)

private theorem fee_cap (E : ℕ → Prop) (x : ℕ) : price E x ≤ 2^807 :=
  ((Row314MiddleRaise.protected_tariff E).bounded x).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807)

/-- An entire punctured binary cylinder around every certified family seed, at
the original buyer's rank for every possible Middle-promotion predicate. -/
theorem punctured {a j : ℕ} (family : Family a) (hj : 3 ≤ j)
    (size : parent a ≤ 288*2^j) (ready : Ready a j) (E : ℕ → Prop) (L t : ℕ) (ht : 0<t) :
    Paid (weight E L) (a+2^(j+3894)*t) := by
  let r : ℕ := 1947
  change Paid (weight E L) (buyer a j r t)
  apply Row314SeedLapDescent.paid (loop_of_cycle ready.1) (loop_of_cycle ready.2)
  have clive : Live (parent (helper a j r t)) := live_shift family hj _
  have blive : Live (parent (buyer a j r t)) := live_shift family (by omega : 3≤j+2*r) _
  change ThreeRow314Price.weight L (price E) _ _ < ThreeRow314Price.weight L (price E) _ _
  rw [ThreeRow314Price.at_open314 clive (by unfold parent; omega),
      ThreeRow314Price.at_open314 blive (by unfold parent; omega)]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (fee_cap E _))
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive E _))
  rw [(forms a j r t).1,(forms a j r t).2]
  let D := 288*2^j*t
  have head : parent a ≤ 3^r*D := (size.trans (Nat.le_mul_of_pos_right _ ht)).trans
    (Nat.le_mul_of_pos_left D (by positivity))
  have gap : 2^808*3^r ≤ 4^r := by decide +kernel
  have base : 0<parent a := by unfold parent; omega
  change 2^807*(parent a+3^r*D) < parent a+4^r*D
  calc
    2^807*(parent a+3^r*D) ≤ 2^807*(3^r*D+3^r*D) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right head _)
    _ = (2^808*3^r)*D := by rw [show (2:ℕ)^808=2^807*2 by rfl]; ring
    _ ≤ 4^r*D := Nat.mul_le_mul_right _ gap
    _ < parent a+4^r*D := by omega

/-- Including displacement zero, the original comparison follows for any
shortcut-invariant predicate under the actual rank induction hypothesis. -/
theorem whole {a j : ℕ} (family : Family a) (hj : 3≤j)
    (size : parent a ≤ 288*2^j) (ready : Ready a j) (E : ℕ → Prop) (L t : ℕ)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Below (weight E L) P (parent (a+2^(j+3894)*t))) :
    Q P (parent (a+2^(j+3894)*t)) := by
  rcases Nat.eq_zero_or_pos t with z|pos
  · simpa [z] using centre ready inv
  · exact Row314CommonRank.pay inv (punctured family hj size ready E L t pos) below

#print axioms punctured
#print axioms whole
end CollatzConjecture.Row314PositiveSeedNeighborhoods
