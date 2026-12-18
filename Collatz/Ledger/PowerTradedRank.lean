import Collatz.Ledger.PowerTradedPrice

/-!
# The rank with a tapered right ceiling

Prices of the left and turn families and prices off the three
families stay fixed. The actual price of an active buyer is
the new ceiling. At the wide tier the same label satisfies the
entire previous prefix at this buyer.
-/
namespace CollatzConjecture.PowerTradedRank
open PowerTradedPrice (cap capL capT capR Wide high ceiling)
open PowerRightReserve (quote)
open PowerCofactorPaths (Door)
open PowerCofactorJoins (left turn right)
open PowerDoorTree (grade gradeL gradeR gradeT)
open PowerDoorDrop (doorL doorT doorR)
open PowerDoorFocus (plan)
open PowerLeftWalk (edge price Grants pay)
open Row314CriticalTransfer (Active Inv Valid Distinct)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 60000
abbrev old := PowerRightReserve.rank

def rank (d : ℕ) := by
  classical
  exact if Door d then min (cap d) (max (grade d) (quote d+1)) else old d

def Tab (P : ℕ → Prop) (d : ℕ) := ∀ c, Door c → cap c<cap d → Q P c

variable {P : ℕ → Prop} {d c v u x y N : ℕ}

theorem at_door (h : Door d) : rank d=min (cap d) (max (grade d) (quote d+1)) := by
  unfold rank
  rw [ite_eq_left h]

theorem away (h : ¬Door d) : rank d=old d := by
  unfold rank
  rw [ite_eq_right h]

theorem range (d : ℕ) : old d≤rank d ∧ rank d≤65537*old d := by
  by_cases h : Door d
  · have m:=PowerTradedPrice.range d
    unfold old
    rw [at_door h,PowerRightReserve.at_door h]
    omega
  rw [away h]
  omega

theorem size (d : ℕ) : d≤rank d := (PowerRightReserve.size d).trans (range d).1

theorem unaltered (h : Door d) (m : cap d=grade d) : rank d=grade d := by
  rw [at_door h,m]
  omega

theorem left_rank (p : 0<u) : rank (left u)=grade (left u) :=
  unaltered (doorL p) (by rw [capL p,gradeL p])

theorem turn_rank (p : 0<u) : rank (turn u)=grade (turn u) :=
  unaltered (doorT p) (by rw [capT p,gradeT p])

theorem grants (l : Below rank P d) : Grants P 0 (rank d-1) := by
  intro u p b
  have f:=plan.includes u p
  have g : rank (edge 0 u)=grade (edge 0 u):=left_rank (by positivity : 0<3^0*u)
  have m:=size (edge 0 u)
  have z : Valid (edge 0 u):=plan.good f
  have a:=z.1
  apply l _ a z.2
  omega

theorem compare (i : Inv P) (l : Below rank P d) (a : 0<x) (b : 0<y)
    (h : price 0 x y<rank d) : P x ↔ P y :=
  pay i (grants l) a b (by omega)

theorem physical (i : Inv P) (l : Below rank P d) (b : plan.floorCost N<rank d)
    (p : 0<x) (a : x≤N) (r : 0<y) (c : y≤N) : P x ↔ P y := by
  have one (z : ℕ) (pos : 0<z) (m : z≤N) : P z ↔ P 1 := by
    apply compare i l pos (by decide)
    exact lt_of_le_of_lt
      (Finset.le_sup (f:=fun w => price 0 w 1) (Finset.mem_range.mpr (by omega : z<N+1))) b
  exact (one x p a).trans (one y r c).symm

theorem reserve (a : Active rank d) : rank d≤quote d := by
  obtain ⟨v,P,i,l,b⟩:=a
  have p:=v.1
  exact le_of_not_gt (fun g => b (compare i l p (by omega) g))

theorem member (a : Active rank d) : Door d := by
  by_contra o
  have w:=reserve a
  rw [away o] at w
  have z:=PowerRightReserve.away o
  unfold old at w
  rw [z] at w
  exact (plan.outside o).not_ge w

theorem charged (a : Active rank d) : rank d=cap d := by
  have h:=member a
  have m:=reserve a
  rw [at_door h] at m ⊢
  omega

theorem distinct : Distinct rank := by
  intro x y a b e
  rw [charged a,charged b] at e
  exact PowerTradedPrice.unique (member a) (member b) e

theorem table (a : Active rank d) (l : Below rank P d) : Tab P d := by
  intro c f b
  have u:=PowerDoorOrder.valid f
  apply l _ u.1 u.2
  rw [charged a,at_door f]
  omega

theorem same (h : Door d) (a : Active rank d) : old d=PowerRightReserve.cap d := by
  have f:=reserve a
  rw [charged a] at f
  have g:=PowerTradedPrice.range d
  unfold old
  rw [PowerRightReserve.at_door h]
  omega

theorem right_old (p : 0<u) (w : Wide u) (a : Active rank (right u))
    (l : Below rank P (right u)) : Below old P (right u) := by
  intro c h r b
  apply l c h r
  have m:=(range c).2
  rw [charged a,ceiling p w,←same (doorR p) a]
  omega

theorem discharge (h : Door d)
    (f : ∀ P : ℕ → Prop, Inv P → Tab P d → Q P d)
    (i : Inv P) (l : Below rank P d) : Q P d := by
  by_contra bad
  exact bad (f P i (table ⟨PowerDoorOrder.valid h,P,i,l,bad⟩ l))

#print axioms range
#print axioms left_rank
#print axioms turn_rank
#print axioms physical
#print axioms reserve
#print axioms charged
#print axioms distinct
#print axioms table
#print axioms same
#print axioms right_old
#print axioms discharge
end
end CollatzConjecture.PowerTradedRank
