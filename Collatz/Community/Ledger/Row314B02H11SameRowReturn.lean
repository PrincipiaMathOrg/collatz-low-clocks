import Collatz.Community.Ledger.Row314B02H11Section9

namespace CollatzConjecture.Row314B02H11SameRowReturn
open Row314B02OddPaths
open Row314B02H11SiblingPrices (receiver)
open Row314B02H11Section9 (z)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def large (t : ℕ) := 132757626595525+205891132094649*t
def small (t : ℕ) := 2835839555258+4398046511104*t

private theorem retained (j : ℕ) : ¬Discounted (receiver j) := by
  rw [Row314B02H11SiblingPrices.receiver_register]
  exact Row314B02H11Unmarked.no_discount Extra _

theorem earlier (t : ℕ) : old (receiver (small t)) < old (receiver (large t)) := by
  rw [Row314B02H11SiblingPrices.receiver_price _ (retained _),
      Row314B02H11SiblingPrices.receiver_price _ (retained _)]
  exact Nat.mul_lt_mul_of_pos_left (by unfold receiver small large; omega) Row314CriticalOriginal.lp

theorem crossed (t : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (below : Below old P (receiver (large t))) :
    (P (receiver (large t)) ↔ P (9*receiver (small t)-1)) ∧
    (P (9*receiver (large t)-1) ↔ P (receiver (small t))) := by
  obtain ⟨lo,_⟩ := Row314B02H11Section9.labels (large t) inv below
  have a := trajectory inv (x:=(2048055056715400065316640033,3176287381997514013796204544)) (y:=(112484024831075582928023153,174449211009120179071170507)) 66 (by decide +kernel) t
  have b := trajectory inv (x:=(95878107053818958853292512545,148695427228043855826637553664)) (y:=(82000854101854099954528862660,127173474825648610542883299603)) 24 (by decide +kernel) t
  have c := trajectory inv (x:=(227561672968377785035182226,352920820221946001532911616)) (y:=(82000854101854099954528862660,127173474825648610542883299603)) 66 (by decide +kernel) t
  have eq0 : value (2048055056715400065316640033,3176287381997514013796204544) t=9*receiver (small t)-1 := by unfold value receiver small; omega
  have eq1 : value (112484024831075582928023153,174449211009120179071170507) t=z (large t) := by unfold value z large; omega
  have eq2 : value (95878107053818958853292512545,148695427228043855826637553664) t=9*receiver (large t)-1 := by unfold value receiver large; omega
  have eq3 : value (227561672968377785035182226,352920820221946001532911616) t=receiver (small t) := by unfold value receiver small; omega
  rw [eq0,eq1] at a
  rw [eq2] at b
  rw [eq3] at c
  exact ⟨lo.trans a.symm,b.trans c.symm⟩

theorem original (t : ℕ) {P : ℕ → Prop} (inv : Inv P)
    (below : Below old P (receiver (large t))) : Q P (receiver (large t)) := by
  have bought := below (receiver (small t)) (by unfold receiver; omega) (by unfold receiver; omega) (earlier t)
  obtain ⟨lo,hi⟩ := crossed t inv below
  exact lo.trans (bought.symm.trans hi.symm)

#print axioms earlier
#print axioms crossed
#print axioms original
end CollatzConjecture.Row314B02H11SameRowReturn
