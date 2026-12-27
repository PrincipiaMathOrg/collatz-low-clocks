import Collatz.Community.Ledger.WalletFiniteOwnerCells
import Collatz.Community.Ledger.WalletLastPivotRank
import Collatz.Community.Ledger.OriginalMarkedOwner
namespace CollatzConjecture.WalletNativeOwnerBudget
open WalletFiniteOwnerCells (Chart Valid valSide)
open OriginalMarkedOwner (tariff)
open Row314CommonRank (parent Guard)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

abbrev Eligible (h : ℕ) := Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep Extra h

theorem excluded (r : Chart) (v : Valid r) (gate : RayPackedStock.Ready r.ticket r.modulus)
    {h u : ℕ} (cls : parent h%r.dyadic=r.residue)
    (reg : r.den*parent h+r.minus=r.plus+3^r.t*u)
    (budget : r.rate*parent h≤tariff (parent h)) : ¬Eligible h := by
  obtain ⟨d,pd,md,price,lo,hi⟩ := WalletFiniteOwnerCells.delivers r v cls reg
  have form := Nat.mod_add_div d r.modulus
  rw [md] at form
  obtain ⟨fl,row,nr,_⟩ := gate (d/r.modulus)
  rw [form] at fl row nr
  have exactPrice : tariff d=d := WalletLastPivotRank.stock_floor row nr fl
  have cheap : tariff d<tariff (parent h) := exactPrice.trans_lt (price.trans_le budget)
  have res : d%9=1 := by omega
  intro miss
  cases hc : r.cross with
  | false =>
    simp [hc,valSide] at lo hi
    apply miss.2.2.2.1
    exact Or.inr (Or.inr (Or.inl ⟨d,pd,res,cheap,⟨_,_,lo.symm⟩,⟨_,_,hi.symm⟩⟩))
  | true =>
    simp [hc,valSide] at lo hi
    apply miss.2.2.2.2
    exact Or.inr (Or.inr ⟨d,pd,res,cheap,⟨_,_,hi.symm⟩,⟨_,_,lo.symm⟩⟩)

theorem unit (r : Chart) (v : Valid r) (gate : RayPackedStock.Ready r.ticket r.modulus)
    (low : r.rate=1) {h u : ℕ} (gd : Guard h) (cls : parent h%r.dyadic=r.residue)
    (reg : r.den*parent h+r.minus=r.plus+3^r.t*u) : ¬Eligible h := by
  apply excluded r v gate cls reg
  simpa only [low,one_mul] using OriginalMarkedOwner.physical gd
#print axioms excluded
#print axioms unit
end CollatzConjecture.WalletNativeOwnerBudget
