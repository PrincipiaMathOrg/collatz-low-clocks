import Collatz.Community.Ledger.Zero81NestedWords
namespace CollatzConjecture.NineSingleTransfers
open TriplingAffineRoute (Form value)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

structure Entry where
  k : ℕ
  stride : ℕ
  h : ℕ
  dh : ℕ
  len : ℕ
  code : ℕ

def parent (r : Entry) : Form := (244+576*r.k,576*r.stride)
def helper (r : Entry) : Form := (r.h,r.dh)
def decode : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x%6 :: decode n (x/6)
def check (r : Entry) : Bool :=
  let w:=decode r.len r.code
  decide (r.k<r.stride ∧ (w.filter (fun o=>decide (4≤o))).length=1 ∧
    Zero81NestedWords.cheap (parent r) (helper r)=true ∧
    follow (fun g=>g==helper r) (parent r) w=some (Zero81NestedWords.endForm (parent r)))

theorem single {r : Entry} (ok : check r=true) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (pay : 0<value (helper r) t → value (helper r) t%9=1 →
      (P (value (helper r) t)↔P (9*value (helper r) t-1))) :
    P (244+576*(r.k+r.stride*t))↔P (9*(244+576*(r.k+r.stride*t))-1) := by
  obtain ⟨_,_,_,route⟩:=of_decide_eq_true ok
  have book:=walk_label inv (k:=t) (afford:=fun g=>g==helper r)
    (fun g gp gu hit=>by obtain rfl:=beq_iff_eq.mp hit;exact pay gp gu) _ _ _ route
  have lhs : value (parent r) t=244+576*(r.k+r.stride*t) := by unfold value parent;dsimp;ring
  have rhs : value (Zero81NestedWords.endForm (parent r)) t=9*(244+576*(r.k+r.stride*t))-1 := by
    unfold value Zero81NestedWords.endForm parent;dsimp; simp only [Nat.mul_add, ←Nat.mul_assoc] <;> omega
  rw [lhs,rhs] at book
  exact book

theorem prices {r : Entry} (ok : check r=true) (t : ℕ) :
    value (helper r) t%1152∈Zero81NestedWords.residues ∧
    value (helper r) t<57*value (parent r) t ∧
    value (helper r) t%82944≠11035 ∧ value (helper r) t%248832∉Zero81NestedWords.nineList :=
  Zero81NestedWords.bounds (of_decide_eq_true ok).2.2.1 t
#print axioms single
#print axioms prices
end CollatzConjecture.NineSingleTransfers
