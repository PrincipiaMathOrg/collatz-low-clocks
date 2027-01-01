import Collatz.Community.Ledger.Lower16DutyIsolation
import Collatz.Community.Ledger.Lower16DutyCutoff
namespace CollatzConjecture.Lower16DutySeparated
open Lower16DutyEndpoints (X z)
open Lower16DutyPlacement (stride)
open Lower16DutyCutoff (k)
open Lower16SiblingPaths (accepts)
set_option exponentiation.threshold 12000
set_option maxHeartbeats 8000000
theorem every (H seed m : ℕ) (odd : Odd m) :
    ∃ u, ∀ n, let t:=seed+m*(u+stride (k+H+1)*n)
              (∃ w,0<w ∧ X t=1+2^20*(4^k*w)) ∧
              ∀ h≤H, accepts (z t%2^h) h=false :=by
  obtain ⟨u,w,positive,all⟩:=Lower16DutyPlacement.placed (k+H+1) seed m odd
  refine ⟨u,?_⟩
  intro n
  let t:=seed+m*(u+stride (k+H+1)*n)
  let v:=w+(3^39*m)*n
  have hit : X t=1+2^20*(4^(k+H+1)*v) :=all n
  constructor
  · refine ⟨4^(H+1)*v,?_,?_⟩
    · dsimp [v];positivity
    · rw [hit,show k+H+1=k+(H+1) by omega,pow_add];ring
  intro h bound
  have even : X t=1+2^20*(4^(k+H)*(2*(2*v))) :=by rw [hit,pow_succ];ring
  exact Lower16DutyIsolation.no_menu even (by omega)
#print axioms every
end CollatzConjecture.Lower16DutySeparated
