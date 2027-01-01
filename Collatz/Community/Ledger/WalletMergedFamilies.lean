import Collatz.Community.Ledger.WalletPairedAll
namespace CollatzConjecture.WalletMergedFamilies
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible)
set_option maxHeartbeats 700000
theorem finite (p : Arm) (L : List Arm) (compat : ∀ q∈L,Compatible p q) (d s m : ℕ) (mo : Odd m) :
    ∃ k r : ℕ,r<2^k ∧ ∀ q∈L,∀ n,let x:=s+2^d*m*(r+2^k*n)
      shortcutStep^[k+d] (val p x)=shortcutStep^[k+d] (val q x) :=by
  induction L generalizing d s m with
  | nil=>exact ⟨0,0,by decide,by simp⟩
  | cons q L inner=>
    obtain ⟨k,r,rb,all⟩:=inner (fun z h=>compat z (List.mem_cons_of_mem _ h)) d s m mo
    let S:=s+2^d*m*r
    obtain ⟨l,w,wb,win⟩:=WalletPairedAll.every (compat q (List.mem_cons_self ..)) (k+d) S m mo
    refine ⟨l+k,r+2^k*w,?_,?_⟩
    · have bound:=Nat.mul_le_mul_left (2^k) (show w+1 ≤ 2^l by omega)
      rw [Nat.mul_add,Nat.mul_one] at bound;rw [Nat.add_comm l k,pow_add];omega
    intro z mem n
    let y:=w+2^l*n
    let x:=s+2^d*m*(r+2^k*y)
    have total : r+2^k*w+2^(l+k)*n=r+2^k*y:=by dsimp [y];rw [pow_add];ring
    dsimp only
    rw [total,show l+k+d=l+(k+d) by omega]
    change shortcutStep^[l+(k+d)] (val p x)=shortcutStep^[l+(k+d)] (val z x)
    rcases List.mem_cons.mp mem with rfl|zt
    · have ident : S+2^(k+d)*m*(w+2^l*n)=x:=by dsimp [S,x,y];rw [pow_add];ring
      have hit:=win n;dsimp only at hit;rw [ident] at hit;exact hit
    · exact WalletMergeClasses.propagate (Nat.le_add_left (k+d) l) (all z zt y)
#print axioms finite
end CollatzConjecture.WalletMergedFamilies
