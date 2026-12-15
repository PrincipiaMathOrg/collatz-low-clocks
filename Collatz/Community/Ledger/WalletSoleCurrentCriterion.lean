import Collatz.Community.Ledger.WalletSoleMiddlePrice
import Collatz.Community.Ledger.WalletSoleStrictSubray
namespace CollatzConjecture.WalletSoleCurrentCriterion
open Row314CommonRank (parent Paid)
open Row314BatchRetainedShield (stock)
open WalletSoleLockPurchases (O)
open WalletSoleStrictSubray (Hard)
open WalletSoleFixedPorts (All)
local notation "D" =>WalletSoleLockPurchases.ordinary.D
local notation "E" =>WalletSoleLockPurchases.crossed.D
local notation "T" =>shortcutStep
theorem original (u j h : ℕ) (addr : parent h=O u) (receipt : All u j) :
    stock (D u)<stock (parent h) ∧ stock (E u)<stock (parent h) ∧
    Paid stock h ∧ Row314PaidCrossed.PaidCrossed stock h :=by
  obtain ⟨o,da,ua,ec,uc⟩:=receipt
  have d :=WalletSoleLockPurchases.ordinary.budget u
  have e :=WalletSoleLockPurchases.crossed.budget u
  rw [←WalletSoleMiddlePrice.ordinary.unit_price,←WalletSoleMiddlePrice.owner_price,←addr] at d
  rw [←WalletSoleMiddlePrice.crossed.unit_price,←WalletSoleMiddlePrice.owner_price,←addr] at e
  refine ⟨d,e,.inr (.inr (.inl ⟨D u,?_,?_,d,?_,?_⟩)),.inr ⟨E u,?_,?_,e,?_,?_⟩⟩
  · unfold WalletSoleLockPurchases.ordinary.D;omega
  · unfold WalletSoleLockPurchases.ordinary.D;omega
  · rw [addr];exact ⟨j+30,j+89,da⟩
  · rw [addr];exact ⟨j+30,j+89,o.symm.trans ua⟩
  · unfold WalletSoleLockPurchases.crossed.D;omega
  · unfold WalletSoleLockPurchases.crossed.D;omega
  · rw [addr];exact ⟨j+30,j+67,uc⟩
  · rw [addr];exact ⟨j+30,j+67,o.symm.trans ec⟩

theorem every (H Z : ℕ) : ∃ a≥Z,∃ k j,∀ t,let u:=a+2^k*t
    Hard u H ∧ All u j ∧ ∀ h,parent h=O u →
      stock (D u)<stock (parent h) ∧ stock (E u)<stock (parent h) ∧
      Paid stock h ∧ Row314PaidCrossed.PaidCrossed stock h :=by
  obtain ⟨a,za,k,j,all⟩:=WalletSoleStrictSubray.every H Z
  exact ⟨a,za,k,j,fun t=>⟨(all t).1,(all t).2,fun h addr=>original _ j h addr (all t).2⟩⟩

#print axioms original
#print axioms every
end CollatzConjecture.WalletSoleCurrentCriterion
