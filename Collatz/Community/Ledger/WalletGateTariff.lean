import Collatz.Community.Ledger.WalletSharedBlocks
import Collatz.Community.Ledger.WalletAllParentOriginal
namespace CollatzConjecture.WalletGateTariff
open WalletGateSearch (Book GoodBook entry test)
open Row314CommonRank (parent Paid)
open OriginalMarkedOwner (tariff)
open WalletDenseTritUpper (C)
def caller (h:ℕ) := parent h
def slope (s:ℕ) := 288*s
theorem paid {L:ℕ} {h s g:Fin L→ℕ} {code:ℕ} (ok:test (fun i=>caller (h i)) (fun i=>slope (s i)) g code=true) :
  ∃ book:Book,Encodable.decode code=some book ∧ 0<book.2.1 ∧ ∀ (i:Fin L) (t:ℕ),
  let x:=h i+s i*(book.1+book.2.1*t)
  let row:=entry book i.val
  let n:=row.2.1+row.2.2*t
  2^(g i)*tariff (C n)<tariff (parent x) ∧ Paid tariff x :=by
  obtain ⟨book,dec,dp,fields⟩:=WalletGateSearch.sound ok
  refine ⟨book,dec,dp,?_⟩
  intro i t
  obtain ⟨cut,lo,hi⟩:=fields i t
  let x:=h i+s i*(book.1+book.2.1*t)
  have ori:caller (h i)+slope (s i)*(book.1+book.2.1*t)=parent x:=by unfold caller parent slope x;ring
  rw [ori] at cut lo hi
  refine ⟨?_,WalletAllParentOriginal.price (g:=g i) ⟨_,_,cut,_,lo,hi⟩⟩
  simpa only [WalletDenseTritOriginal.fee] using cut.trans_le (WalletRowOriginalPrice.physical (parent x))
theorem blocks (N g:ℕ) :
    ∃ b d K J e v,0<d ∧ ∀ i<N,∀ t,
      let x:=b+d*t+i
      let n:=e+v*t
      2^g*tariff (C n)<tariff (parent x) ∧ shortcutStep^[K] (parent x)=shortcutStep^[J] (C n) ∧
          shortcutStep^[K] (9*parent x-1)=shortcutStep^[J] (9*C n-1) ∧ Paid tariff x :=
    WalletGateBlocks.blocks N g tariff WalletDenseTritOriginal.fee WalletRowOriginalPrice.physical
#print axioms paid
#print axioms blocks
end CollatzConjecture.WalletGateTariff
