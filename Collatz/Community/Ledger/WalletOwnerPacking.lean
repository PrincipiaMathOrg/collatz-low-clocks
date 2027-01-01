import Collatz.Community.Ledger.WalletConvergentOwners
namespace CollatzConjecture.WalletOwnerPacking
open Row314CommonRank (parent Guard Paid)
open Row314TariffBottom (Protected)
open Row314SmallerTransfers (Meets)
abbrev Same (a b : ℕ) := Meets a b ∧ Meets (9*a-1) (9*b-1)

private theorem flip {a b : ℕ} (same : Meets a b) : Meets b a :=by
  obtain ⟨i,j,eq⟩:=same
  exact ⟨j,i,eq.symm⟩

theorem equal_bill {W : ℕ → ℕ} {h k : ℕ} (a : ¬Paid W h) (b : ¬Paid W k)
    (hit : Same (parent h) (parent k)) : W (parent h)=W (parent k) :=by
  have leq {i j : ℕ} (u : ¬Paid W i) (m : Same (parent i) (parent j)) :
      W (parent i) ≤ W (parent j) :=by
    apply Nat.le_of_not_gt
    intro cheaper
    exact u (Or.inr (Or.inr (Or.inl ⟨parent j,by unfold parent;omega,by unfold parent;omega,cheaper,m.1,m.2⟩)))
  exact Nat.le_antisymm (leq a hit) (leq b ⟨flip hit.1,flip hit.2⟩)

theorem cap {s h : ℕ} {f : ℕ → ℕ} (t : Protected s f) (branch : h%8=7) (ex : h%32768≠20871) :
    f (parent h) ≤ s :=by
  have off : parent h%4608≠946 :=by unfold parent;omega
  have bound:=t.dominated (parent h)
  simpa [Row314CompSixRank.price,WalletProtectedMinimum.not_raised branch ex,off] using bound

theorem residue {h k a b : ℕ} (hr : h%8=7) (kr : k%8=7) (same : a*parent h=b*parent k) :
    a%1152=b%1152 :=by
  have canon {i : ℕ} (r : i%8=7) : 425*parent i ≡ 2 [MOD 2304] :=by
    unfold Nat.ModEq parent;omega
  have eq : a*(425*parent h)=b*(425*parent k) :=by
    calc
      _ = 425*(a*parent h) :=by ring
      _ = 425*(b*parent k) :=congrArg (425*·) same
      _ = _ :=by ring
  have form : a*2 ≡ b*2 [MOD 2304] := ((canon hr).mul_left a).symm.trans
    (eq ▸ ((canon kr).mul_left b))
  unfold Nat.ModEq at form;omega

theorem bound {s L : ℕ} {f : ℕ → ℕ} (t : Protected s f) (fp : ∀ b,0<f b)
    (D : Finset ℕ) (eligible : ∀ h∈D,Guard h ∧ h%8=7 ∧ h%32768≠20871 ∧ ¬Paid (Row314TariffBottom.weight s f L) h)
    (same : ∀ h∈D,∀ k∈D, Same (parent h) (parent k)) : D.card ≤ (s+1151)/1152 :=by
  classical
  let slot := fun h=>(f (parent h)-1)/1152
  apply (show (Finset.range ((s+1151)/1152)).card=(s+1151)/1152 from Finset.card_range _).le.trans'
  apply Finset.card_le_card_of_injOn slot
  · intro h hh
    obtain ⟨_,r,ex,_⟩:=eligible h hh
    have top:=cap t r ex
    have low:=fp (parent h)
    simp only [Finset.mem_coe,Finset.mem_range]
    unfold slot;omega
  · intro h hh k hk hit
    obtain ⟨gh,rh,_,uh⟩:=eligible h hh
    obtain ⟨gk,rk,_,uk⟩:=eligible k hk
    have bill:=equal_bill uh uk (same h hh k hk)
    rw [WalletConvergentOwners.at_guard gh,WalletConvergentOwners.at_guard gk] at bill
    have congruent:=residue rh rk bill
    dsimp [slot] at hit
    have ph:=fp (parent h)
    have pk:=fp (parent k)
    have fee_eq : f (parent h)=f (parent k) :=by omega
    rw [fee_eq] at bill
    have value_eq:=Nat.eq_of_mul_eq_mul_left pk bill
    unfold parent at value_eq;omega

#print axioms residue
#print axioms bound
end CollatzConjecture.WalletOwnerPacking
