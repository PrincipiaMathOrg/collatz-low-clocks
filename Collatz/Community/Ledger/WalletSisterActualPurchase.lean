import Collatz.Community.Ledger.WalletSisterOriginalRay
import Collatz.Community.Ledger.WalletCalledSister
namespace CollatzConjecture.WalletSisterActualPurchase
open WalletWholeCalledExit (O B)
open WalletCalledSisterCore (F D)
open WalletSisterOriginalRay (V J)
open WalletSisterEnd (d)
open Row314CommonRank (parent Paid)
open OriginalMarkedOwner (tariff)

theorem paid (t : ℕ) : ∃ r<2^(J t+d t),∀ k h,parent h=O (V t r k) → Paid tariff h :=by
  apply WalletSisterOriginalRay.priced
  intro v foot
  have ⟨don,own,cheap⟩:=WalletCalledSister.price v foot
  rwa [don,own]

theorem literal (t : ℕ) : ∃ r<2^(J t+d t),∀ k,Paid tariff ((O (V t r k))/288) :=by
  obtain ⟨r,rb,all⟩:=paid t
  refine ⟨r,rb,?_⟩
  intro k
  apply all k
  unfold parent O
  omega

theorem location (t r : ℕ) (rb : r<2^(J t+d t)) :
    3^30*2^(J t+d t)≤V t r 1 ∧ B (V t r 1)<2^(J t+105) :=by
  have positive : 0<2^(J t+d t) :=Nat.two_pow_pos _
  have width : 2^(J t+d t)≤2^(J t)*2097152 :=by
    rw [pow_add (2:ℕ) (J t) (d t)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (WalletSisterEnd.bounds t).2.1)
  have pos:=Nat.two_pow_pos (J t)
  unfold V B
  rw [pow_add (2:ℕ) (J t) 105]
  simp only [Nat.mul_one]
  constructor <;> omega

#print axioms paid
#print axioms literal
#print axioms location
end CollatzConjecture.WalletSisterActualPurchase
