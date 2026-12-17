import Collatz.Community.Ledger.RayExitNegativeLift
import Collatz.Community.Ledger.RayExitDoubleBudget
import Collatz.Community.Ledger.Ray40OddAbsoluteBudget
import Collatz.Community.Ledger.Row314BudgetBasin
import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-! The original helper c buys a whole subprogression in every negative
height-two prefix, even when the two final labels differ. -/
namespace CollatzConjecture.RayExitNegativePayment
open Function
open Ray40IntervalGeometry (buyer)
open Ray40OddAbsoluteBudget (c)
open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old NewPurchase)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Source)
open Row314CommonRank (parent)
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000

def Paid (v : ℕ) : Prop :=
  Supports old (c v) (c v) ∧ previous (c v)=c v ∧
    previous (c v)<previous (buyer v) ∧ NewPurchase (buyer v) ∧
    ∀ h, parent h=buyer v → ¬Source h

theorem physical (a u l g : ℕ) (odd : u%2=1)
    (large : 4*RayExitDoubleBudget.M ≤ RayExitDoubleBudget.helper a)
    (gok : l+4124≤2*g) :
    ∃ r, r<4^(5*g) ∧ ∀ z, Paid (a+2^l*u*(r+4^(5*g)*z)) := by
  obtain ⟨r,hr,all⟩:=RayExitDoubleBudget.physical a u l g odd large gok
  refine ⟨r,hr,?_⟩
  intro z
  let v:=a+2^l*u*(r+4^(5*g)*z)
  have sup : Supports old (c v) (c v) := by
    rw [show c v=RayExitDoubleBudget.helper v from Ray40OddAbsoluteBudget.helper_equation v]
    apply Row314BudgetBasin.support Row314GlobalLinearPrice.old_price
    let k:=2*(5*g)+(l+5)
    let d:=RayExitDoubleBudget.helper v
    refine ⟨shortcutStep^[k] d,shortcutStep^[k] (9*d-1),⟨k,0,rfl⟩,⟨k,0,rfl⟩,
      (all z).1,(all z).2.1,?_⟩
    rw [← Nat.mul_assoc]
    exact (all z).2.2
  obtain ⟨same,lt,paid⟩:=Ray40OddAbsoluteBudget.prepaid_fixed (v:=v) sup
  refine ⟨sup,same,lt,paid,?_⟩
  intro h eq src
  apply src.prepaid
  rw [eq]
  exact paid

theorem negative (N : ℕ) (hN : 8≤N) :
    ∃ a D : ℕ, 0<D ∧ ∀ i : ℕ,
      RayExitNegativeLift.Phase N (a+D*i) ∧ Paid (a+D*i) := by
  obtain ⟨p,hp,phase⟩:=RayExitNegativeLift.lift N (4*RayExitDoubleBudget.M) hN
  let l:=N+12
  let g:=l+4124
  have large : 4*RayExitDoubleBudget.M≤RayExitDoubleBudget.helper p :=
    hp.trans (by unfold RayExitDoubleBudget.helper;omega)
  obtain ⟨r,_,receipt⟩:=physical p 1 l g (by decide) large (by unfold g;omega)
  refine ⟨p+2^l*r,2^l*4^(5*g),by positivity,?_⟩
  intro i
  rw [show p+2^l*r+2^l*4^(5*g)*i=p+2^l*(r+4^(5*g)*i) by ring]
  have paid:=receipt i
  rw [Nat.mul_one] at paid
  exact ⟨phase _,paid⟩

#print axioms physical
#print axioms negative
end CollatzConjecture.RayExitNegativePayment
