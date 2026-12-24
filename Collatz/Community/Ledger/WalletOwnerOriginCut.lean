import Collatz.Community.Ledger.WalletGlobalFloorOriginal
import Collatz.Community.Ledger.WalletOwnerNinetySeven
namespace CollatzConjecture.WalletOwnerOriginCut
open WalletGlobalFloorFamily (candidate)
open OriginalMarkedOwner (tariff)
open Row314CommonRank (Guard parent)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314PaidCrossed (Crossed)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem ticket {e u : ℕ} (pu : 0<u) :
    0<candidate e u ∧ candidate e u%9=1 ∧ tariff (candidate e u)=candidate e u := by
  obtain ⟨n,hn⟩ := WalletGlobalFloorFamily.index e pu
  obtain ⟨fl,mod,nr,_⟩ := WalletFloorOriginal.gated .near n
  rw [←hn] at fl mod nr
  have price := WalletLastPivotRank.stock_floor mod nr fl
  exact ⟨(WalletGlobalFloorFamily.start e pu).1,(WalletGlobalFloorOriginal.unit_tariff (e:=e) pu).2,price⟩

theorem receipt {h e u : ℕ} (reg : 512*parent h+19=3^(48+e)*u)
    (budget : 2^65*parent h ≤ tariff (parent h) ∨ 59≤e ∧ Guard h) : Crossed tariff h := by
  have cls : parent h%32=18 := by unfold parent; omega
  obtain ⟨lo,hi,middle,unit⟩ := WalletOwnerNinetySeven.native cls reg
  have pu : 0<u := by apply Nat.pos_of_ne_zero; rintro rfl; rw [Nat.mul_zero] at reg; omega
  obtain ⟨pd,row,price⟩ := ticket (e:=e) pu
  have small : tariff (candidate e u)<tariff (parent h) := by
    rw [price]
    rcases budget with mid | ⟨deep,gd⟩
    · exact middle.trans_le mid
    · exact (unit deep).trans_le (OriginalMarkedOwner.physical gd)
  exact ⟨_,pd,row,small,⟨4,111+e,hi.symm⟩,⟨5,112+e,lo.symm⟩⟩

abbrev Eligible (h : ℕ) :=
  Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep Extra h

theorem middle {h : ℕ} (hit : 3^48∣512*parent h+19)
    (price : 2^65*parent h ≤ tariff (parent h)) : ¬Eligible h := by
  obtain ⟨u,reg⟩ := hit
  have crossed := receipt (e:=0) reg (Or.inl price)
  intro res
  exact res.2.2.2.2 (Or.inr (Or.inr crossed))

theorem unit {h : ℕ} (hit : 3^107∣512*parent h+19) (gd : Guard h) : ¬Eligible h := by
  obtain ⟨u,reg⟩ := hit
  have crossed := receipt (e:=59) reg (Or.inr ⟨le_rfl,gd⟩)
  intro res
  exact res.2.2.2.2 (Or.inr (Or.inr crossed))

#print axioms ticket
#print axioms receipt
#print axioms middle
#print axioms unit
end CollatzConjecture.WalletOwnerOriginCut
