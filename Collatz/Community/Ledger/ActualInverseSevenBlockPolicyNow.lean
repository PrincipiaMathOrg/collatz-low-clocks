import Collatz.Community.Ledger.ActualInverseBlockPolicySmallNow
import Collatz.Community.Ledger.ActualInverseBlockPolicySevenData0Now
import Collatz.Community.Ledger.ActualInverseBlockPolicySevenData1Now
import Collatz.Community.Ledger.ActualInverseBlockPolicySevenData2Now

namespace CollatzConjecture.ActualInverseSevenBlockPolicyNow
open ActualInverseBlockPolicyCoreNow
open Function
set_option maxHeartbeats 4000000

private theorem seven (y : ℕ) (hy : 0 < y) (hu : y%3≠0) :
    Packet 7 19 y := by
  apply lift_packet 7 19 y hy hu
  intro r hr
  have h : r < 6561 := hr
  by_cases h0 : r < 2187
  · exact ActualInverseBlockPolicySevenData0Now.table r (by omega) h0
  by_cases h1 : r < 4374
  · exact ActualInverseBlockPolicySevenData1Now.table r (by omega) h1
  exact ActualInverseBlockPolicySevenData2Now.table r (by omega) h

/-- Concatenate the fixed seven-block policy with the pinned finite
remainder certificates. No optimality claim and no grade search. -/
theorem policy (p y : ℕ) (hy : 0 < y) (hu : y%3≠0) :
    Packet p ((19*p+13)/7) y := by
  induction p using Nat.strong_induction_on generalizing y with
  | ind p ih =>
      by_cases hp : p ≤6
      · exact ActualInverseBlockPolicySmallNow.small p y hp hy hu
      have first := seven y hy hu
      have part := compose 7 (p-7) 19 ((19*(p-7)+13)/7) y first
        (fun x hx xu => ih (p-7) (by omega) x hx xu)
      rw [show 7+(p-7)=p by omega,
        show 19+(19*(p-7)+13)/7=(19*p+13)/7 by omega] at part
      exact part

/-- Sharper actual affine preword for the grade compiler: p odd
blocks use K ticks with 7K ≤19p+13. -/
theorem bounded_prefix (p y : ℕ) (hy : 0 < y) (hu : y%3≠0) :
    ∃ K S x : ℕ, p ≤ K ∧ 7*K ≤19*p+13 ∧ 0 < x ∧ x%3≠0 ∧
      3^p*x+S=2^K*y ∧ S ≤2^K*3^p ∧
      ∀ v : ℕ,
        shortcutStep^[K] (x+2^K*9*v)=y+3^(p+2)*v ∧
        3^p*(x+2^K*9*v)+S=2^K*(y+3^(p+2)*v) := by
  obtain ⟨K,S,x,hK,hcap,xp,xu,bal,hS,word⟩ :=
    whole p ((19*p+13)/7) y (policy p y hy hu)
  exact ⟨K,S,x,hK,by omega,xp,xu,bal,hS,word⟩

#print axioms policy
#print axioms bounded_prefix
end CollatzConjecture.ActualInverseSevenBlockPolicyNow
