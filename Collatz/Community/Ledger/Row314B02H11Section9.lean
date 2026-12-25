import Collatz.Community.Ledger.Row314B02H11SiblingPrices
import Collatz.Community.Ledger.Row314B02H11Unmarked
import Collatz.Community.Ledger.Row314B02OddPaths
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor013

namespace CollatzConjecture.Row314B02H11Section9
open Row314B02OddPaths
open Row314CriticalOriginal (old L)
open Row314B02H11SiblingPrices (receiver sibling)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def z (j : ℕ) := 171471480578+847288609443*j
private def b : Line := (16239699611794,80244904034304)
private def s : Line := (16021119240082,79164837199872)
private def y : Line := (125002709325485,617673396283947)
private def x : Line := (375008127976451,1853020188851841)
private def middle : Line := (91126975098194297,450283905890997363)
private def lo : Line := (171471480578,847288609443)
private def hi : Line := (1543243325005,7625597484987)
private def indexLine : Line := (55628886250,274877906944)

private theorem retained (j : ℕ) : ¬Discounted (receiver j) := by
  rw [Row314B02H11SiblingPrices.receiver_register]
  exact Row314B02H11Unmarked.no_discount Extra _

private theorem receiver_room {P : ℕ → Prop} (j : ℕ) (below : Below old P (receiver j)) :
    Room P b j := by
  refine ⟨?_,below⟩
  change old (receiver j)=Row314CostedPointed.K*(2^30*receiver j)
  rw [Row314B02H11SiblingPrices.receiver_price j (retained j)]
  unfold L
  ring

private theorem right {P : ℕ → Prop} (inv : Inv P) : Rel P b (upper b) hi := by
  have initial := ordinary inv b (upper b) y 24 (by decide +kernel)
  have first := purchased inv b (152455474,603979776) indexLine y middle 64
    Row314Shared54Coupons.wallet93 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have second := purchased inv b (9757149490,38654705664) indexLine hi middle 70
    Row314Shared54Coupons.wallet333 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact chain initial (chain first (flip second))

theorem labels (j : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (receiver j)) :
    (P (receiver j) ↔ P (z j)) ∧ (P (9*receiver j-1) ↔ P (9*z j-197)) := by
  have paid := below (sibling j) (by unfold sibling; omega) (by unfold sibling; omega)
    (Row314B02H11SiblingPrices.earlier j (retained j))
  have a := trajectory inv (x:=b) (y:=x) 24 (by decide +kernel) j
  have c := trajectory inv (x:=upper s) (y:=x) 43 (by decide +kernel) j
  have e := trajectory inv (x:=s) (y:=lo) 43 (by decide +kernel) j
  rw [upper_value s (by decide +kernel)] at c
  have u := right inv j (receiver_room j below)
  rw [upper_value b (by decide +kernel)] at u
  have addr : value hi j=9*z j-197 := by unfold value hi z; omega
  rw [addr] at u
  exact ⟨a.trans (c.symm.trans (paid.symm.trans e)),u⟩

theorem original_iff (j : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (receiver j)) :
    Q P (receiver j) ↔ (P (z j) ↔ P (9*z j-197)) := by
  obtain ⟨a,c⟩ := labels j inv below
  exact ⟨fun q => a.symm.trans (q.trans c),fun q => a.trans (q.trans c.symm)⟩

theorem minimum_cut (j m : ℕ) {P : ℕ → Prop} (inv : Inv P) (below : Below old P (receiver j))
    (least : ∀ n, 0 < n → n < m → (P n ↔ P 1)) (fail : ¬Q P (receiver j)) :
    16777216*m ≤ 1594323*receiver j-7159382 := by
  by_contra h
  apply fail
  apply (original_iff j inv below).2
  have a : 0 < z j ∧ z j < m ∧ 0 < 9*z j-197 ∧ 9*z j-197 < m := by
    unfold z
    unfold receiver at h
    omega
  exact (least _ a.1 a.2.1).trans (least _ a.2.2.1 a.2.2.2).symm

#print axioms labels
#print axioms original_iff
#print axioms minimum_cut
end CollatzConjecture.Row314B02H11Section9
