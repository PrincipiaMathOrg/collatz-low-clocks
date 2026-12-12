import Collatz.Community.Ledger.Zero81ClassBook
import Collatz.Community.Ledger.Zero81RankPurchases
namespace CollatzConjecture.Zero81CheckedPurchases
open Zero81HeightThreeCells Zero81ClassBook Zero81RankPurchases
open TriplingNineStackedThree
theorem bookOriginal {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {k : ℕ}
    (hit : accepts k=true) (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (244+576*k)) :
    P (244+576*k)↔P (9*(244+576*k)-1) := by
  obtain ⟨w,_,ok,e⟩:=resolve hit
  rw [e] at below ⊢
  exact original ok inv _ below

theorem booked (w : Cell) (mem : w∈rows) (j n : ℕ) (digit : j∈digits w) :
    Removed (B w (j+27*n)) := by
  have period := of_decide_eq_true (List.all_eq_true.mp period27 w mem)
  have check:=safeDigits digit n period
  refine ⟨w,j+27*n,List.all_eq_true.mp verified w mem,rfl,?_⟩
  unfold Safe ThreeHeightFourNineRank.Nine
  exact of_decide_eq_true check

theorem bookSuccessor {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (w : Cell) (mem : w∈rows) (j n : ℕ) (digit : j∈digits w) :
    let b:=244+576*(w.k+w.stride*(j+27*n))
    TriplingAgreementBelowWith ThreeHeightSixRank.W P b → (P b↔P (9*b-1)) := by
  dsimp only
  intro budget
  have eq:=physical w (j+27*n)
  rw [←eq] at budget ⊢
  obtain ⟨v,t,ok,eq',safe⟩:=booked w mem j n digit
  rw [eq'] at budget ⊢;exact successor ok inv t safe budget

theorem namedOriginal {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (w : Cell) (mem : w∈rows) (u : ℕ) :
    let b:=2^(770+54*(w.first+w.period*u))-12
    TriplingAgreementBelowWith EvenCoverActualParent.W P b → (P b↔P (9*b-1)) := by
  have ok:=List.all_eq_true.mp verified w mem
  obtain ⟨n,e⟩:=power ok u
  dsimp only
  rw [e,Nat.add_sub_cancel]
  exact original ok inv n
#print axioms bookOriginal
#print axioms booked
#print axioms bookSuccessor
#print axioms namedOriginal
end CollatzConjecture.Zero81CheckedPurchases
