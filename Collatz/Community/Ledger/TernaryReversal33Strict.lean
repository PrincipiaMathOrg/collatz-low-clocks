import Collatz.Community.Ledger.TernaryReversal33Address
import Collatz.Community.Ledger.TernaryReversal33Frontier
import Collatz.Community.Ledger.FundedPopulationResidual
namespace CollatzConjecture.TernaryReversal33Strict
open Finset TriplingNineStackedThree EvenCoverActualParent
open TernaryReversal33Address (idx)
open FundedParentGeometry (outer height)
set_option exponentiation.threshold 1200
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
theorem growth (t : ℕ) : 2^780<outer t ∧ t<outer t := by
  let z:=2^height t
  have lo : 2^486≤z := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold height;omega)
  have high : t≤z := by
    have i:=Nat.lt_two_pow_self (n:=height t)
    change height t<z at i
    unfold height at i;omega
  change 2^780<23698162860765431943225*2^300*z-101 ∧ t<23698162860765431943225*2^300*z-101
  omega

theorem strict (u : ℕ) :
    (∃ w∈FundedFullFrontier.frontier (outer (idx u)),outer (idx u)≤w ∧ w<2*outer (idx u)+1430 ∧
      w%3456=2026) ∧ TernaryReversal33Frontier.frontier (outer (idx u))=∅ := by
  let t:=idx u
  obtain ⟨bot,fee,_⟩:=FundedParentCosts.costs t
  constructor
  · exact FundedPopulationResidual.surviving_gate (growth t).1 bot fee (FundedFullFrontier.previous_false t)
      (fun j h=>(FundedParentGeometry.inside t j h).2.1)
  apply TernaryReversal33Frontier.empty
  exact Bool.or_eq_true_iff.mpr (Or.inr (TernaryReversal33Address.hits u))

theorem cofinal (N : ℕ) : ∃ b,N<b ∧ (FundedFullFrontier.frontier b).Nonempty ∧
    TernaryReversal33Frontier.frontier b=∅ := by
  have large:= (growth (idx N)).2
  have gt : N<outer (idx N) := by unfold idx at large ⊢;omega
  obtain ⟨⟨w,keep,_⟩,empty⟩:=strict N
  exact ⟨outer (idx N),gt,⟨w,keep⟩,empty⟩
#print axioms growth
#print axioms strict
#print axioms cofinal
end CollatzConjecture.TernaryReversal33Strict
