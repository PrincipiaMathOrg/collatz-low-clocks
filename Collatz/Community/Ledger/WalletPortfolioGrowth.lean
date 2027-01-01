import Collatz.Community.Ledger.WalletConvergentOwners
import Collatz.Community.Ledger.WalletDivisorGrowth
namespace CollatzConjecture.WalletPortfolioGrowth
open Row314CommonRank (parent)
open WalletConvergentOwners (Valid Admits)

theorem halves {M : ℕ} (D : Finset ℕ) (ne : D.Nonempty) (mp : 0<M)
    (div : ∀ h∈D,parent h∣M) : 0<M/2 ∧ D.card ≤ (M/2).divisors.card :=by
  classical
  obtain ⟨a,ha⟩:=ne
  have top:=Nat.le_of_dvd mp (div a ha)
  have positive : 0<M/2 :=by unfold parent at top;omega
  refine ⟨positive,Finset.card_le_card_of_injOn (fun h=>parent h/2) ?_ ?_⟩
  · intro h hh
    apply Nat.mem_divisors.mpr
    refine ⟨?_,positive.ne'⟩
    obtain ⟨k,eq⟩:=div h hh
    have even : parent h=2*(parent h/2) :=by unfold parent;omega
    refine ⟨k,?_⟩
    calc
      M/2 = (2*((parent h/2)*k))/2 :=by rw [eq,←Nat.mul_assoc,←even]
      _ = _ :=Nat.mul_div_cancel_left _ (by decide)
  · intro h _ k _ eq
    change parent h/2=parent k/2 at eq
    unfold parent at eq;omega

theorem power {L s r : ℕ} (lp : 0<L) (rp : 0<r) (D : Finset ℕ) (ne : D.Nonempty)
    (valid : ∀ h∈D,Valid h) (wallet : Admits L s (fun h=>h∈D)) :
    D.card^r ≤ (r^r)^(2^r)*(41*s) :=by
  obtain ⟨M,mp,room,ds⟩:=(WalletConvergentOwners.attainable lp ne valid).mp wallet
  obtain ⟨np,card⟩:=halves D ne mp ds
  exact ((Nat.pow_le_pow_left card r).trans (WalletDivisorGrowth.divisor np rp)).trans
    (Nat.mul_le_mul_left _ (by omega))

#print axioms halves
#print axioms power
end CollatzConjecture.WalletPortfolioGrowth
