import Collatz.Community.Ledger.TernaryReversal36Frontier
namespace CollatzConjecture.TernaryReversalResidual
open FundedParentGeometry (outer height)
open PositiveReversalCells (Cell)
open Finset
open private reduce cycle from Collatz.Community.Ledger.TernaryReversal36Address
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

/-- The 81st exponent progression has a constant parent address modulo 3^9. -/
theorem address (u : ℕ) : outer (81*u)%19683=15643 := by
  let K:=23698162860765431943225
  let z:=K*2^300*2^height (81*u)
  have e : 300+height (81*u)=786+4374*u := by unfold height;omega
  have eq : z=K*2^786*(2^4374)^u := by
    dsimp only [z];rw [Nat.mul_assoc,←pow_add,e,pow_add,pow_mul,Nat.mul_assoc]
  have first : (K*2^786)%19683=15744 := reduce _ _ _ _ (by decide +kernel)
  have step : (15744*2^4374)%19683=15744 := reduce _ _ _ _ (by decide +kernel)
  have ph : z%19683=15744 := by rw [eq];exact cycle _ _ _ _ first step u
  change (z-101)%19683=15643
  clear_value z
  clear * - ph
  have total:=Nat.mod_add_div z 19683
  omega

theorem off {b : ℕ} (phase : b%19683=15643) : TernaryReversal36Frontier.covers b=false := by
  let avoids (w : Cell) := decide (19683 ∣ w.parent.2 ∧ w.parent.1%19683≠15643)
  have absent (xs : List Cell) (all : xs.all avoids=true) :
      xs.any (fun w=>b%w.parent.2==w.parent.1)=false := by
    apply Bool.eq_false_iff.mpr;intro yes
    obtain ⟨w,mem,addr⟩:=List.any_eq_true.mp yes
    obtain ⟨dvd,ne⟩:=of_decide_eq_true (List.all_eq_true.mp all w mem)
    apply ne;rw [←beq_iff_eq.mp addr,Nat.mod_mod_of_dvd _ dvd,phase]
  have a : TernaryReversal30Book.covers b=false := absent TernaryReversal30Book.rows (by decide +kernel)
  have b' : TernaryReversal33Book.covers b=false := absent TernaryReversal33Book.rows (by decide +kernel)
  have c : TernaryReversal36Rescue.covers b=false := absent TernaryReversal36Rescue.rows (by decide +kernel)
  simp only [TernaryReversal36Frontier.covers,TernaryReversal33Price.covers,a,b',c,Bool.false_or]

theorem live (u : ℕ) : ∃ w∈TernaryReversal36Frontier.frontier (outer (81*u)),
    outer (81*u)≤w ∧ w<2*outer (81*u)+1430 ∧ w%3456=2026 := by
  let t:=81*u
  have no:=off (address u)
  have eq : TernaryReversal36Frontier.frontier (outer t)=FundedFullFrontier.frontier (outer t) := by
    simp only [TernaryReversal36Frontier.frontier,TernaryReversal33Frontier.frontierOf,t,no,Bool.false_eq_true,ite_false]
  rw [show 81*u=t from rfl,eq]
  obtain ⟨bot,fee,_⟩:=FundedParentCosts.costs t
  exact FundedPopulationResidual.surviving_gate (TernaryReversal33Strict.growth t).1 bot fee
    (FundedFullFrontier.previous_false t) (fun j h=>(FundedParentGeometry.inside t j h).2.1)
#print axioms address
#print axioms off
#print axioms live
end CollatzConjecture.TernaryReversalResidual
