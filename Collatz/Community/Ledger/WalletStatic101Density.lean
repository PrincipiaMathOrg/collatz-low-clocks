import Collatz.Community.Ledger.WalletStatic101
import Collatz.Community.Ledger.WalletBoundedPaid
import Collatz.Community.Ledger.PairedWalkDensity
namespace CollatzConjecture.WalletStatic101Density
open WalletStatic101 (C)
open WalletWholeCalledExit (O Y)
open WalletPairedWords (Arm val)
open PairedWalk (words fraction)
open Filter Topology
local notation "T" => shortcutStep

def small : Arm :=⟨0,1,by decide⟩
def large : Arm :=⟨(3^101-1)/2,3^101,Odd.pow (by decide : Odd 3)⟩

theorem density : Tendsto (fraction small large) atTop (𝓝 1) :=by
  apply PairedWalk.compatible_density
  exact ⟨101,0,by simp [small,large]⟩

private theorem half (u : ℕ) : T (2*u)=u :=by
  unfold shortcutStep
  rw [if_pos (even_two_mul _)]
  omega

theorem from_word {v U V t u d:ℕ} (W:ℕ→ℕ)
    (low : W (C U)≤2^30*C U) (floor:O v≤W (O v))
    (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(240+t)*V)
    (value : 3^(138+t)*V=1+2*u) (hit : u%2^d ∈ words small large d) :
    WalletBoundedPaid.Bounded W (O v/288) ((465+t)+(1+d)) :=by
  classical
  obtain ⟨lower,upper,phone⟩:=WalletStatic101.contacts head shell
  have pos : 0<U :=by
    by_contra! z
    have zero : U=0 :=by omega
    rw [zero,Nat.mul_zero] at shell
    omega
  have pay:=low.trans_lt ((WalletStatic101.cash pos head).trans_le floor)
  rw [value] at upper phone
  have own:T^[465+t] (9*O v-1)=2*(val large u):=by
    unfold val large
    norm_num at upper ⊢
    omega
  have don:T^[257+t] (9*C U-1)=2*(val small u):=by
    rw [show val small u=u by simp [val,small]]
    omega
  have agree: T^[d] (val small u)=T^[d] (val large u):=by
    have proof:= (Finset.mem_filter.mp hit).2 (u/2^d)
    rwa [Nat.mod_add_div] at proof
  have split_clock (k x:ℕ) : T^[k+(1+d)] x=T^[d] (T (T^[k] x)) :=by
    rw [show k+(1+d)=d+(1+k) by omega,Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_one]
  have after:T^[((465+t)+(1+d))] (9*O v-1)=T^[((257+t)+(1+d))] (9*C U-1):=by
    rw [split_clock,split_clock,own,don,half,half]
    exact agree.symm
  have op:Row314CommonRank.parent (O v/288)=O v:=by clear * - v;unfold Row314CommonRank.parent O;omega
  refine Or.inr (Or.inr (Or.inl ⟨C U,by unfold C;omega,by unfold C;omega,?_,?_,?_⟩))
  · rwa [op]
  · rw [op];exact ⟨465,by omega,257,by omega,lower⟩
  · rw [op];exact ⟨_,le_rfl,_,by omega,after⟩
#print axioms density
#print axioms from_word
end CollatzConjecture.WalletStatic101Density
