import Collatz.Community.Ledger.ExactEvenGateCriterion
import Collatz.Community.Ledger.ExactGateNinetySeven
import Collatz.Community.Ledger.PilotHeightFourWallet

namespace CollatzConjecture.ExactGateNinetySevenStrict
open Function EvenCoverActualParent ExactEvenGateCriterion SeparatePilotLifts ExactGateNinetySeven

set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

/-- The new price covers the entire positive low224 cylinder, including all
positive multipliers 2 mod 9, at its actual original rank. -/
theorem all_lifts {z : ℕ} (phase : z%9=2) :
    W (parent 97 732 z)=81000*parent 97 732 z ∧ accepts (parent 97 732 z)=true := by
  obtain ⟨i,f,low,high⟩:=location97 phase
  have fee : W (parent 97 732 z)=81000*parent 97 732 z := by
    rw [f];exact PilotHeightFourWallet.price low high
  obtain ⟨l,r⟩:=purchases (by omega : 0<z)
  refine ⟨fee,of_receipts ((by decide : 99≤768).trans (le_max_left _ _))
    ((by decide : 732≤768).trans (le_max_left _ _)) ?_ ?_⟩
  · exact ⟨l.1,l.2.trans_eq fee.symm⟩
  · exact ⟨r.1,r.2.trans_eq fee.symm⟩

/-- The previous complete finite classifier rejects this cofinal subfamily.
Both of the new exact-rank purchases succeed. -/
theorem strict (t : ℕ) : SeparateWalletCriterion.passes (B t)=false ∧ accepts (B t)=true := by
  have yes:=all_lifts (cofactor t)
  rw [←form t] at yes
  refine ⟨old_false (d:=2^99) yes.1 (by have :=large t;omega) (by decide +kernel) ?_ ?_,yes.2⟩
  · exact fun j hj=>floor t j (hj.trans (limit t))
  · exact fun j hj=>no_meeting t j (hj.trans (limit t))

theorem cofinal (N : ℕ) : ∃ k, N<244+288*k ∧ (56+72*k)%32=16 ∧
    ¬2^19 ∣ 56+72*k ∧ SeparateWalletCriterion.passes (244+288*k)=false ∧
    accepts (244+288*k)=true := by
  let t:=N+centre 97
  obtain ⟨k,row,_,height⟩:=location97 (cofactor t)
  rw [←form t] at row
  obtain ⟨old,yes⟩:=strict t
  have grow : a t<2^(a t) := Nat.lt_two_pow_self
  have room : N<B t := by dsimp only [B,a,t] at grow ⊢;omega
  have guard : ¬2^19 ∣ 56+72*k := by
    intro div
    obtain ⟨q,eq⟩:=(by decide : (32:ℕ) ∣ 2^19).trans div
    omega
  exact ⟨k,row ▸ room,height,guard,row ▸ old,row ▸ yes⟩

#print axioms all_lifts
#print axioms strict
#print axioms cofinal
end CollatzConjecture.ExactGateNinetySevenStrict
