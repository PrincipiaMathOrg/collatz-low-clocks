import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.WalletPhysicalInjective
namespace CollatzConjecture.WalletCurrentOrbitComponents
open Row314PrepaidFrontier (old)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Row314SmallerTransfers (Meets)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CostedPointed (K)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private guard_one from Collatz.Community.Ledger.Row314OwnTwoLift
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

theorem shape {b : ℕ} (row : b%576=82) : WalletPhysicalInjective.Shape K b (old b) :=by
  classical
  by_cases mark : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra b
  · exact Or.inl (Row314CostlyTerminalLift.at_discount mark)
  have addr : parent (2*(b/576))=b :=by unfold parent;omega
  have live : ThreeRow224Price.Live b :=addr ▸ live_of_guard (guard_one (b/576))
  have invoice : old b=K*(fee b*b) :=by
    calc
      old b = K*Row314CostedPointed.oldWeight Row314FootRank.high fee b := Row314CostlyTerminalLift.at_retained mark
      _ = _ := congrArg (K*·) (ThreeRow314Price.at_open314 live (by omega))
  have off : b%4608≠946 :=by omega
  unfold Row314TwoFamilyIndependentPointed.fee at invoice
  rw [Row314TwoFamilyPrice.off_six _ off] at invoice
  by_cases shield : Shield b
  · rw [Row314FlexiblePrice.at_low _ row shield] at invoice
    exact Or.inr ⟨30,by decide,invoice⟩
  · rw [Row314FlexiblePrice.at_grade _ row shield] at invoice
    exact Or.inr ⟨96+32*min 15 (Row314OwnOneFullGradeTable.grade (Row314FootRank.idx b)),by omega,invoice⟩

theorem price_injective {a b : ℕ} (x : a%576=82) (y : b%576=82) (price : old a=old b) : a=b :=by
  exact WalletPhysicalInjective.injective (Nat.succ_pos _) (by omega) (by omega) (shape x) (by simpa only [price] using shape y)

def Linked (b d : ℕ) : Prop :=
  (Meets b d ∧ Meets (9*b-1) (9*d-1)) ∨ (Meets b (9*d-1) ∧ Meets (9*b-1) d)

private theorem flip {a b : ℕ} (m : Meets a b) : Meets b a :=by
  obtain ⟨i,j,eq⟩:=m
  exact ⟨j,i,eq.symm⟩

theorem symm {a b : ℕ} : Linked a b → Linked b a :=by
  rintro (⟨lo,hi⟩|⟨lo,hi⟩)
  · exact Or.inl ⟨flip lo,flip hi⟩
  · exact Or.inr ⟨flip hi,flip lo⟩

theorem least {h d : ℕ} (src : Source h) (dp : 0<d) (unit : d%9=1) (edge : Linked (parent h) d) :
    old (parent h) ≤ old d :=by
  apply Nat.le_of_not_gt
  intro cheap
  apply src.crossed
  rcases edge with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨d,dp,unit,cheap,lo,hi⟩)))
  · exact Or.inr ⟨d,dp,unit,cheap,lo,hi⟩

theorem unique {h k : ℕ} (a : Source h) (b : Source k) (edge : Linked (parent h) (parent k)) : h=k :=by
  have eq := Nat.le_antisymm (least a (by unfold parent;omega) (by unfold parent;omega) edge)
    (least b (by unfold parent;omega) (by unfold parent;omega) (symm edge))
  have ra := (Row314CostedPointed.only_height_one a.callback).1
  have rb := (Row314CostedPointed.only_height_one b.callback).1
  have same:=price_injective ra rb eq
  unfold parent at same;omega

def Basin (b : ℕ) : Prop := (∃ i : ℕ,shortcutStep^[i] b=1) ∧ (∃ j : ℕ,shortcutStep^[j] (9*b-1)=1)

theorem at_most_one {h k : ℕ} (a : Source h) (b : Source k) (ha : Basin (parent h)) (hb : Basin (parent k)) : h=k :=by
  obtain ⟨⟨i,ih⟩,⟨j,jh⟩⟩:=ha
  obtain ⟨⟨l,lk⟩,⟨m,mk⟩⟩:=hb
  exact unique a b (Or.inl ⟨⟨i,l,ih.trans lk.symm⟩,⟨j,m,jh.trans mk.symm⟩⟩)
#print axioms price_injective
#print axioms least
#print axioms unique
#print axioms at_most_one
end CollatzConjecture.WalletCurrentOrbitComponents
