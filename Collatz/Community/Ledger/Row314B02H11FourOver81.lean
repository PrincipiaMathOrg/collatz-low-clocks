import Collatz.Community.Ledger.Row314B02H11Section9

namespace CollatzConjecture.Row314B02H11FourOver81
open Row314B02OddPaths
open Row314B02H11SiblingPrices (receiver)
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxRecDepth 16000

def lowerRep (j : ℕ) := 11894311239+58773123072*j
def upperRep (j : ℕ) := 801960474655+3962711310336*j

theorem transfers (j : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (receiver j)) :
    (P (receiver j) ↔ P (lowerRep j)) ∧ (P (9*receiver j-1) ↔ P (upperRep j)) := by
  obtain ⟨lo,_⟩ := Row314B02H11Section9.labels j inv below
  have yl := trajectory inv (x:=(11894311239,58773123072)) (y:=(171471480578,847288609443))
    12 (by decide +kernel) j
  have fromB := trajectory inv (x:=(146157296506145,722204136308736)) (y:=(125002709325485,617673396283947))
    24 (by decide +kernel) j
  have fromY := trajectory inv (x:=(801960474655,3962711310336)) (y:=(125002709325485,617673396283947))
    26 (by decide +kernel) j
  have addr : 9*receiver j-1=value (146157296506145,722204136308736) j := by unfold receiver value; omega
  rw [addr]
  exact ⟨lo.trans yl.symm,fromB.trans fromY.symm⟩

theorem minimum_cut (m j : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (receiver j))
    (least : ∀ n, 0 < n → n < m → (P n ↔ P 1)) (fail : ¬Q P (receiver j)) :
    81*m ≤ 4*receiver j-121 := by
  obtain ⟨a,b⟩ := transfers j inv below
  by_contra contra
  have small : 0 < lowerRep j ∧ lowerRep j < m ∧ 0 < upperRep j ∧ upperRep j < m := by
    unfold receiver at contra
    unfold lowerRep upperRep
    omega
  exact fail (a.trans ((least _ small.1 small.2.1).trans ((least _ small.2.2.1 small.2.2.2).symm.trans b.symm)))

#print axioms transfers
#print axioms minimum_cut
end CollatzConjecture.Row314B02H11FourOver81
