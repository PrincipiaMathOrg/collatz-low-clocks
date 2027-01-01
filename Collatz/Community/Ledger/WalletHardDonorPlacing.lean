import Collatz.Community.Ledger.WalletHardDonorWords
namespace CollatzConjecture.WalletHardDonorPlacing
open WalletHardSharpSpine (a Head)
set_option maxHeartbeats 350000
private theorem mask {L target x : ℕ} (lp : 0<L) (lt : target<L)
    (eq : (L-target+x)%L=0) : x%L=target :=by
  have y : (L-target+x)%L=(L-target+target)%L :=by
    rw [eq,show L-target+target=L by omega,Nat.mod_self]
  have k : x%L=target%L:=Nat.ModEq.add_left_cancel' (L-target) y
  simpa only [Nat.mod_eq_of_lt lt] using k
theorem place {h t w : ℕ} (head : Head h t w) (m q e target : ℕ)
    (om : Odd m) (bound : target<2^e) :
    ∃ r<2^e,∀ n,∃ v, Head h (t+2^h*m*(r+2^e*n)) v ∧ (3^q*v)%2^e=target :=by
  let s:=3^q*(3^44*m)
  have os : Odd s :=(show Odd (3:ℕ) by decide).pow.mul ((show Odd (3^44:ℕ) by decide +kernel).mul om)
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (2^e-target+3^q*w) s e os
  refine ⟨r,rb,?_⟩
  intro n
  let i:=r+2^e*n
  refine ⟨w+3^44*m*i,?_,?_⟩
  · unfold Head at head ⊢;rw [WalletHardSharpSpine.affine,head];dsimp [i];ring
  · apply mask (Nat.two_pow_pos _) bound
    have eq : 2^e-target+3^q*(w+3^44*m*i)=2^e*(u+s*n) :=by
      rw [←all n];dsimp [s,i];ring
    rw [eq,Nat.mul_mod_right]
theorem from_odd (h e seed m q target : ℕ) (odd : Odd m) (bound : target<2^e) :
    ∃ R<2^(h+e),∀ n,∃ w, Head h (seed+m*(R+2^(h+e)*n)) w ∧ (3^q*w)%2^e=target :=by
  have odd' : Odd (3^44*m) :=(show Odd (3^44:ℕ) by decide +kernel).mul odd
  obtain ⟨r,rb,u,all⟩:=WalletSuffixKernel.residue (a seed) (3^44*m) h odd'
  have base : Head h (seed+m*r) u :=by
    unfold Head;rw [WalletHardSharpSpine.affine]
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.mul_assoc] using all 0
  obtain ⟨s,sb,run⟩:=place base m q e target odd bound
  refine ⟨r+2^h*s,?_,?_⟩
  · rw [pow_add]
    calc
      _ < 2^h+2^h*s :=Nat.add_lt_add_right rb _
      _ = 2^h*(s+1) :=by ring
      _ ≤ _ :=Nat.mul_le_mul_left _ sb
  intro n
  have eq : seed+m*(r+2^h*s+2^(h+e)*n)=seed+m*r+2^h*m*(s+2^e*n) :=by rw [pow_add];ring
  rw [eq];exact run n
#print axioms from_odd
end CollatzConjecture.WalletHardDonorPlacing
