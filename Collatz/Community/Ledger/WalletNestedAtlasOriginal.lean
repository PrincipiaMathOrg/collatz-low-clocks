import Collatz.Community.Ledger.WalletNestedAtlasCore
import Collatz.Community.Ledger.WalletChartOriginalEvery
namespace CollatzConjecture.WalletNestedAtlasOriginal
open WalletNestedAtlasCore (check owner)
open WalletTernaryPorts (donor arm)
open WalletCriticalBookPrices (idx index_eq)
open WalletCriticalBookTransfer (Licensed)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314PaidCrossed (PaidCrossed)

theorem pay {z e} (valid : check z e = true) (t : ℕ) (lic : Licensed z (e.r+e.m*t)) :
    old (donor e t) < old (owner z e t) ∧ PaidCrossed old (idx z (e.r+e.m*t)) := by
  obtain ⟨_, _, pr, lo, hi⟩ := WalletNestedAtlasCore.verified valid t
  have cheaper : old (donor e t) < old (owner z e t) := by
    calc
      _ ≤ K * donor e t := WalletCurrentGateBlocks.ceiling _
      _ < K * (2^30 * owner z e t) := Nat.mul_lt_mul_of_pos_left pr (Nat.succ_pos _)
      _ = _ := (WalletCriticalBookTransfer.price lic).symm
  refine ⟨cheaper, ?_⟩
  simp only [owner,index_eq] at lo hi cheaper
  have pos : 0 < donor e t := by unfold donor WalletLadderWords.C; omega
  have res : donor e t % 9 = 1 := by unfold donor WalletLadderWords.C; omega
  cases dir : e.crossed
  · simp [dir,arm] at lo hi
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨_,pos,res,cheaper,⟨_,_,lo⟩,⟨_,_,hi⟩⟩)))
  · simp [dir,arm] at lo hi
    exact Or.inr ⟨_,pos,res,cheaper,⟨_,_,lo⟩,⟨_,_,hi⟩⟩

theorem excludes {z e} (valid : check z e = true) (t : ℕ) (lic : Licensed z (e.r+e.m*t)) :
    ¬ Row314ResidualBuyerRank.Source (idx z (e.r+e.m*t)) :=
  fun src => src.crossed (pay valid t lic).2

#print axioms pay
#print axioms excludes
end CollatzConjecture.WalletNestedAtlasOriginal
