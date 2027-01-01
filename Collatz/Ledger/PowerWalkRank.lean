import Collatz.Ledger.PowerLeftWalk
import Collatz.Ledger.PowerTernaryBudget

/-!
# Concentrating all comparisons on a chosen family

On the family use the existing door grade. Outside, charge strictly
more than the maximum grade needed on a cheapest left walk. The
family contains one fixed left ray, so this price is finite.
-/
namespace CollatzConjecture.PowerWalkRank
open PowerLeftWalk (edge Grants price)
open PowerCofactorPaths (Door)
open PowerDoorTree (grade)
open Row314CriticalTransfer (Inv Valid Active Distinct Link)
open Row314CommonRank (Below)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 34000

structure Plan where
  family : ℕ → Prop
  k : ℕ
  includes : ∀ u, 0 < u → family (edge k u)
  inside : ∀ ⦃d⦄, family d → Door d

namespace Plan
variable (S : Plan) {P : ℕ → Prop} {d x y v u : ℕ}

def rank (d : ℕ) : ℕ := by
  classical
  exact if S.family d then grade d else max d (price S.k d (9*d-1)) + 1

def Prior (P : ℕ → Prop) (d : ℕ) :=
  ∀ c, S.family c → grade c < grade d → Q P c

theorem chosen (h : S.family d) : S.rank d=grade d := by
  unfold rank
  exact ite_eq_left h

theorem outside (h : ¬S.family d) : price S.k d (9*d-1) < S.rank d := by
  unfold rank
  rw [ite_eq_right h]
  omega

theorem size (d : ℕ) : d ≤ S.rank d := by
  unfold rank PowerDoorTree.grade
  split_ifs <;> omega

theorem good (h : S.family d) : Valid d := PowerDoorOrder.valid (S.inside h)

theorem grants (l : Below S.rank P v) : Grants P S.k (S.rank v-1) := by
  intro u p b
  have f:=S.includes u p
  have pos:=(S.good f).1
  have a:=S.size (edge S.k u)
  rw [S.chosen f] at a
  apply l _ pos (S.good f).2
  rw [S.chosen f]
  omega

theorem compare (inv : Inv P) (l : Below S.rank P v) (a : 0 < x) (b : 0 < y)
    (h : price S.k x y < S.rank v) : P x ↔ P y :=
  PowerLeftWalk.pay inv (S.grants l) a b (by omega)

theorem paid (out : ¬S.family d) (ok : Valid d) (inv : Inv P)
    (l : Below S.rank P d) : Q P d := by
  have p:=ok.1
  exact S.compare inv l p (by omega) (S.outside out)

theorem member (a : Active S.rank d) : S.family d := by
  obtain ⟨ok,_,i,l,bad⟩:=a
  exact Classical.byContradiction (fun o => bad (S.paid o ok i l))

theorem lower (h : S.family d) (l : Below S.rank P d) : S.Prior P d := by
  intro c f b
  exact l c (S.good f).1 (S.good f).2 (by rw [S.chosen f,S.chosen h];exact b)

theorem complete (h : S.family d) (inv : Inv P) (g : S.Prior P d) :
    Below S.rank P d := by
  intro c p _ less
  rw [S.chosen h] at less
  by_cases f : S.family c
  · rw [S.chosen f] at less
    exact g c f less
  have b:=(S.outside f).trans less
  apply PowerLeftWalk.pay (b:=price S.k c (9*c-1)) inv _ p (by omega) le_rfl
  exact fun u a l => g _ (S.includes u a) (l.trans_lt b)

theorem active_iff (d : ℕ) : Active S.rank d ↔
    S.family d ∧ ∃ P : ℕ → Prop, Inv P ∧ S.Prior P d ∧ ¬Q P d := by
  constructor
  · intro a
    have f:=S.member a
    obtain ⟨_,P,i,l,n⟩:=a
    exact ⟨f,P,i,S.lower f l,n⟩
  rintro ⟨f,P,i,l,n⟩
  exact ⟨S.good f,P,i,S.complete f i l,n⟩

theorem address (h : S.family d) : OwnOne d ∧ d%294912=7570 :=
  PowerDoorOrder.plan.valid (S.inside h)

theorem distinct : Distinct S.rank := by
  intro x y a b e
  have f:=S.member a
  have g:=S.member b
  rw [S.chosen f,S.chosen g] at e
  exact PowerDoorOrder.plan.unique (S.address f).2 (S.address g).2 e

theorem reserve (a : Active S.rank d) : grade d ≤ price S.k d (9*d-1) := by
  have f:=S.member a
  obtain ⟨ok,P,i,l,n⟩:=a
  have p:=ok.1
  rw [←S.chosen f]
  exact le_of_not_gt (fun b => n (S.compare i l p (by omega) b))

def floorCost (N : ℕ) := (Finset.range (N+1)).sup (fun x => price S.k x 1)

theorem physical (inv : Inv P) (l : Below S.rank P v) {N : ℕ}
    (b : S.floorCost N < S.rank v) (p : 0 < x) (a : x ≤ N)
    (r : 0 < y) (c : y ≤ N) : P x ↔ P y := by
  have one (z : ℕ) (pos : 0 < z) (m : z ≤ N) : P z ↔ P 1 := by
    apply S.compare inv l pos (by decide)
    exact lt_of_le_of_lt
      (Finset.le_sup (f:=fun w => price S.k w 1) (Finset.mem_range.mpr (by omega : z < N+1))) b
  exact (one x p a).trans (one y r c).symm

#print axioms paid
#print axioms active_iff
#print axioms distinct
#print axioms reserve
#print axioms physical
end Plan
end
end CollatzConjecture.PowerWalkRank
