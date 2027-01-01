import Collatz.Community.Ledger.WalletMatchedStock
import Collatz.Community.Ledger.WalletCalledSister
namespace CollatzConjecture.WalletMatchedTariff
open WalletMatchedStock
open WalletWholeCalledExit (O)
open OriginalMarkedOwner (tariff)
open Row314FootCallerCheap (Called)
theorem unit {a : Tile} (ok : Good a) (t : ℕ) (called : Called (C a t))
    (row : ∀ k,(a.floor+a.stride*k)%2304=2098)
    (unraised : ∀ k,¬Row314OwnThreeFourFive.Raised (a.floor+a.stride*k)) :
    tariff (C a t)=C a t ∧ C a t<O (V a t) :=by
  obtain ⟨_,lt,k,eq⟩:=line ok t
  exact ⟨WalletLastPivotRank.stock_floor (by rw [eq];exact row k) (by rw [eq];exact unraised k) (.inl (.inl called)),lt⟩
theorem unit112 (t : ℕ) :
    tariff (C tile112 t)=C tile112 t ∧ C tile112 t<O (V tile112 t) :=by
  apply unit good112 t (called112 t)
  · intro k;change (38665594162+38654705664*k)%2304=2098;omega
  · intro k;simp only [tile112,Row314OwnThreeFourFive.Raised];omega
theorem unit368 (t : ℕ) :
    tariff (C tile368 t)=C tile368 t ∧ C tile368 t<O (V tile368 t) :=by
  apply unit good368 t (called368 t)
  · intro k;change (38665594162+38654705664*k)%2304=2098;omega
  · intro k;simp only [tile368,Row314OwnThreeFourFive.Raised];omega
theorem unit496 (t : ℕ) :
    tariff (C tile496 t)=C tile496 t ∧ C tile496 t<O (V tile496 t) :=by
  apply unit good496 t (called496 t)
  · intro k;change (38665594162+38654705664*k)%2304=2098;omega
  · intro k;simp only [tile496,Row314OwnThreeFourFive.Raised];omega
theorem unit272 (t : ℕ) :
    tariff (C tile272 t)=C tile272 t ∧ C tile272 t<O (V tile272 t) :=by
  apply unit good272 t (called272 t)
  · intro k;change (1565526467890+2473901162496*k)%2304=2098;omega
  · intro k;simp only [tile272,Row314OwnThreeFourFive.Raised];omega
theorem unit68 (t : ℕ) :
    tariff (C tile68 t)=C tile68 t ∧ C tile68 t<O (V tile68 t) :=by
  apply unit good68 t (called68 t)
  · intro k;change (21754160434+77309411328*k)%2304=2098;omega
  · intro k;simp only [tile68,Row314OwnThreeFourFive.Raised];omega
theorem unit196 (t : ℕ) :
    tariff (C tile196 t)=C tile196 t ∧ C tile196 t<O (V tile196 t) :=by
  apply unit good196 t (called196 t)
  · intro k;change (21754160434+77309411328*k)%2304=2098;omega
  · intro k;simp only [tile196,Row314OwnThreeFourFive.Raised];omega
theorem unit182 (t : ℕ) :
    tariff (C tile182 t)=C tile182 t ∧ C tile182 t<O (V tile182 t) :=by
  apply unit good182 t (called182 t)
  · intro k;change (829879100722+1236950581248*k)%2304=2098;omega
  · intro k;simp only [tile182,Row314OwnThreeFourFive.Raised];omega
#print axioms unit496
end CollatzConjecture.WalletMatchedTariff
