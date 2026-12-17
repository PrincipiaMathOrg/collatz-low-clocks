import Collatz.Community.Ledger.OriginalGapRows
import Collatz.Community.Ledger.HeavyLockShieldWitness
namespace CollatzConjecture.OriginalShieldCashShape
open OriginalGapRows (span clock Cash)
open HeavyLockShieldWitness (buyer q)
open private even_lift from Collatz.Community.Ledger.HeavyLockShieldWitness

theorem seed (H : ℕ) : ∃ v w, w%2=1 ∧ 1412977733636+(847288609443*27)*v=2^H*w := by
  obtain ⟨v,w,eq⟩:=even_lift 1412977733636 (847288609443*27) H (by decide)
  by_cases odd : w%2=1
  · exact ⟨v,w,odd,eq⟩
  · refine ⟨v+2^H,w+847288609443*27,by omega,?_⟩
    rw [Nat.mul_add,Nat.mul_add,←Nat.add_assoc,eq,Nat.mul_comm (847288609443*27)]
def trow (H v z : ℕ) := 27*(v+2^(H+1)*z)
theorem exact_depth {H v w : ℕ} (odd : w%2=1) (eq : 1412977733636+(847288609443*27)*v=2^H*w) (z : ℕ) :
    ∃ k, k%2=1 ∧ 940+6561*q (trow H v z)=2^(H+9)*k := by
  refine ⟨w+2*(847288609443*27)*z,by omega,?_⟩
  have base : 940+6561*q (trow H v z)=512*((1412977733636+(847288609443*27)*v)+
      2^H*(2*(847288609443*27)*z)) := by unfold q trow;rw [pow_succ];ring
  rw [base,eq,pow_add]
  ring
theorem physical (H : ℕ) : ∃ n v u, 0<u ∧ u ≤ span n ∧ ∀ z,
    let t:=trow H v (u+span n*(z+1))
    (27∣t) ∧ (∃ k, k%2=1 ∧ 940+6561*q t=2^(H+9)*k) ∧
    Row314TwoFamilyIndependentFootprints.Shield (buyer t) ∧ Cash (clock n) (buyer t) := by
  obtain ⟨v,w,odd,eq⟩:=seed H
  let a:=buyer (27*v)
  let d:=576*66119763456*27*2^(H+1)
  have dp : 0<d := by dsimp [d];positivity
  have shape (k : ℕ) : buyer (trow H v k)=a+d*k := by dsimp [a,d,buyer,q,trow];ring
  obtain ⟨n,u,up,ub,all⟩:=OriginalGapRows.uniform_subray a d dp
  refine ⟨n,v,u,up,ub,fun z=>⟨⟨_,rfl⟩,exact_depth odd eq _,HeavyLockShieldWitness.shield _,?_⟩⟩
  rw [shape];exact all z
#print axioms seed
#print axioms exact_depth
#print axioms physical
end CollatzConjecture.OriginalShieldCashShape
