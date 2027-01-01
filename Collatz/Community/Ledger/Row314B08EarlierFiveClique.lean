import Collatz.Community.Ledger.Row314B08EarlierPort
import Collatz.Community.Ledger.Row314B08FiveHeads

namespace CollatzConjecture.Row314B08EarlierFiveClique

open Axis36OddGate (Agree B N)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion)
open Row314B08FiveHeads (LowerPort UpperPort lower upper val raw_lower raw_upper)
open Row314B08SixArms (Y3)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
set_option autoImplicit false

abbrev Port := Sum LowerPort UpperPort

def atPort : Port → ℕ → ℕ
  | .inl l => val (lower l)
  | .inr u => val (upper u)

/-- Open the earlier original buyer and its strict induction premise from the same later Below. -/
theorem earlier (excluded : BuyerExclusion) {w v : ℕ} (lt : w < v)
    {P : ℕ → Prop} (below : Below old P (buyer v)) :
    Agree P (buyer w) ∧ Below old P (buyer w) := by
  have price := Row314B08EarlierPort.earlier_price excluded lt
  constructor
  · exact below (buyer w) (by unfold buyer B; omega) (by unfold buyer B; omega) price
  · intro c positive unit small
    exact below c positive unit (small.trans price)

/-- Current-buyer label comparisons preserve their physical sides until the buyer is funded. -/
theorem sides (excluded : BuyerExclusion) (v : ℕ)
    {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (below : Below old P (buyer v)) :
    (∀ l, P (buyer v) ↔ P (val (lower l) v)) ∧
    (∀ u, P (9*buyer v-1) ↔ P (val (upper u) v)) := by
  obtain ⟨ll,ua,_,uc⟩ := Row314B08SixArms.labels excluded v inv below
  constructor
  · intro l
    cases l with
    | selected => exact ll
    | physical => exact (show ShortcutMeets (buyer v) (val (lower .physical) v) from
        ⟨35,0,raw_lower v⟩).label inv
  · intro u
    cases u with
    | first =>
      rw [show val (upper .first) v = 9*N v+2 by change 6000803777+10460353203*v = 9*(666755975+1162261467*v)+2; omega]
      exact ua
    | second => exact (show ShortcutMeets (9*buyer v-1) (val (upper .second) v) from
        ⟨35,0,raw_upper v⟩).label inv
    | third =>
      rw [show val (upper .third) v = Y3 v by change 54007233902+94143178827*v = 81*(666755975+1162261467*v)-73; omega]
      exact uc

/-- Any two of the five earlier heads now have the same label. -/
theorem clique (excluded : BuyerExclusion) {w v : ℕ} (lt : w < v) (a b : Port)
    {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (below : Below old P (buyer v)) :
    P (atPort a w) ↔ P (atPort b w) := by
  obtain ⟨paid,prev⟩ := earlier excluded lt below
  obtain ⟨left,right⟩ := sides excluded w inv prev
  have edge (i : Port) : P (buyer w) ↔ P (atPort i w) := by
    cases i with
    | inl l => exact left l
    | inr u => exact (show P (buyer w) ↔ P (9*buyer w-1) from paid).trans (right u)
  exact (edge a).symm.trans (edge b)

/-- Contacts may select either earlier side independently, including the same earlier port. -/
theorem original (excluded : BuyerExclusion) {w v : ℕ} (lt : w < v)
    (l : LowerPort) (u : UpperPort) (a b : Port)
    (lo : ShortcutMeets (val (lower l) v) (atPort a w))
    (hi : ShortcutMeets (val (upper u) v) (atPort b w))
    {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (below : Below old P (buyer v)) :
    Agree P (buyer v) := by
  obtain ⟨left,right⟩ := sides excluded v inv below
  exact (left l).trans ((lo.label inv).trans ((clique excluded lt a b inv below).trans
    ((hi.label inv).symm.trans (right u).symm)))

#print axioms earlier
#print axioms sides
#print axioms clique
#print axioms original
end CollatzConjecture.Row314B08EarlierFiveClique
