import Collatz.Community.Ledger.WalletRay29UnitMenu
import Collatz.Community.Ledger.WalletUnitDonorCone
import Collatz.Community.Ledger.OriginalSourceDisjoint
import Collatz.Community.Ledger.Row314GlobalLinearPrice
namespace CollatzConjecture.WalletRay29OriginalGrade
open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open WalletRay29UnitMenu (root)
local notation "T" => shortcutStep

theorem physical (t : ℕ) (at_row : (root.eval t)%576=82) :
    Supports old (root.eval t) (old (root.eval t)) :=by
  intro P inv below
  apply WalletRay29UnitMenu.support inv
  intro y pos unit upper
  have floor : root.eval t≤old (root.eval t) :=Row314BatchMixedPrice.physical Extra at_row
  exact below y pos unit ((Row314GlobalLinearPrice.old_price y).trans_lt (upper.trans_le floor))

def b29 (R : ℕ) :=5004055690642+2972033482752*R
theorem original (r : ℕ) : Supports old (b29 (2^19768*r)) (old (b29 (2^19768*r))) :=by
  have row : (b29 (2^19768*r))%576=82 :=by
    unfold b29;rw [Nat.add_mod,Nat.mul_mod,show 2972033482752%576=0 by decide +kernel];simp
  have same : b29 (2^19768*r)=root.eval (177147*r) :=by
    change 5004055690642+2972033482752*(2^19768*r)=5004055690642+2^19792*(177147*r)
    rw [←Nat.mul_assoc,←Nat.mul_assoc,show 2972033482752*2^19768=2^19792*177147 by decide +kernel]
  rw [same] at row ⊢;exact physical _ row

theorem neighborhoods {b h k : ℕ} (bp : 0<b) (lo : T^[h] b=1) (hi : T^[k] (9*b-1)=1)
    (depth : ℕ) : ∃ M, M=WalletUnitDonorCone.depthOf b h k (2^4096) depth ∧ depth≤M ∧ b<2^M ∧
      ∀ x, x%2^M=b → x≤old x → Supports old x (old x) :=by
  obtain ⟨M,j,N,form,deep,sm,jp,cheap,grant⟩:=WalletUnitDonorCone.quantified b h k bp lo hi (2^4096) depth
  refine ⟨M,form,deep,sm,?_⟩
  intro x res floor P inv below
  let t:=x/2^M
  have e : x=b+2^M*t :=by have v:=Nat.mod_add_div x (2^M);rw [res] at v;exact v.symm
  apply e.symm ▸ grant t inv
  intro i bound
  by_cases zero : t=0
  · simp only [zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    have w:=WalletUnitDonorArithmetic.walk inv 3 8
    change P 1 ↔ P 8
    exact (show T^[3] 8=1 by decide +kernel) ▸ w.symm
  · let d:=1+8*(3^j*t*i)
    have eligible : d%9=1 :=by
      obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le jp
      unfold d;rw [pow_add,show 1+8*(3^2*3^v*t*i)=1+9*(8*3^v*t*i) by ring];simp
    have price : 2^4096*d<x :=by
      rw [e];exact (Nat.mul_le_mul_left _ (Nat.le_succ d)).trans_lt (cheap t i (Nat.pos_of_ne_zero zero) bound)
    exact below d (by unfold d;omega) eligible ((Row314GlobalLinearPrice.old_price d).trans_lt (price.trans_le floor))

#print axioms original
#print axioms neighborhoods
end CollatzConjecture.WalletRay29OriginalGrade
