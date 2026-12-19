import Collatz.Ledger.PowerResidueWeight

/-!
# Turning a residue strategy into a linear agreement interval

Ordinary size can increase in an individual call. The integer
price strictly decreases and dominates the recovery cost of every
argument on the path after multiplication by the unit fee.
-/
namespace CollatzConjecture.PowerResidueDescent
open PowerResidueWeight (Table Good weight price self_le)
open PowerPairTransfer (Inv)
open PowerOddPrefix (F fee Before)
open PowerOddInterval (recover)
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000

variable {P : ℕ → Prop} {A : Table} {s V W L x y n : ℕ}

theorem walk {x : ℕ} (g : Good A L W (3^s)) (i : Inv P) (a : 1 ≤ s)
    (l : Before P s V) (p : 0<x) (cash : fee s*price A L x < V) :
    F P s x ↔ F P s 1 := by
  by_cases b : x=1
  · rw [b]
  obtain ⟨_,m,y,u,e,t,d⟩:=g.move (by omega : 1<x)
  have c:=lt_of_le_of_lt (Nat.mul_le_mul_left (fee s) d.le) cash
  have h:=PowerResidueMove.preserves i a l u e
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (self_le A L x)) cash)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (self_le A L y)) c)
  exact h.trans (walk g i a l t c)
termination_by price A L x
decreasing_by exact d

theorem bound (g : Good A L W (3^s)) (x : ℕ) : price A L x ≤ W*x :=
  Nat.mul_le_mul_right _ (g.bound x)

theorem progression (g : Good A L W (3^s)) (i : Inv P) (a : 1 ≤ s)
    (l : Before P s V) (p : 0<x) (cash : fee s*(W*x)<V) :
    F P s x ↔ F P s 1 :=
  walk g i a l p (lt_of_le_of_lt (Nat.mul_le_mul_left _ (bound g x)) cash)

theorem unit (g : Good A L W (3^s)) (i : Inv P) (a : 1 ≤ s)
    (l : Before P s V) (u : x%3≠0) (cash : fee s*(W*x)<V) :
    P x ↔ P 1 := by
  have p : 0<x := by omega
  have c:=lt_of_le_of_lt (Nat.mul_le_mul_left (fee s)
    ((self_le A L x).trans (bound g x))) cash
  have d:=lt_of_le_of_lt (Nat.mul_le_mul_left (fee s) (show 1≤x by omega)) c
  exact (recover i a l u c).symm.trans ((progression g i a l p cash).trans
    (recover i a l (by decide : 1%3≠0) d))

theorem reach (i : Inv P) (p : 0<x) :
    ∃ y, y%3≠0 ∧ y≤2*x ∧ (P x ↔ P y) := by
  obtain ⟨j,z,o,e⟩:=Nat.exists_eq_two_pow_mul_odd p.ne'
  have b:=Nat.le_mul_of_pos_left z (by positivity : 0<2^j)
  have h:=Nat.odd_iff.mp o
  have f:=PowerSixShort.turn i (x:=z) (y:=(3*z+1)/2) h (by omega)
  exact ⟨(3*z+1)/2,by omega,by omega,
    (show P x ↔ P z by rw [e,PowerRayUnit.powers i]).trans f⟩

theorem interval (g : Good A L W (3^s)) (i : Inv P) (a : 1 ≤ s)
    (l : Before P s V) (p : 0<x) (cash : 2*W*fee s*x<V) : P x ↔ P 1 := by
  obtain ⟨y,u,m,h⟩:=reach i p
  apply h.trans
  apply unit g i a l u
  rw [show 2*W*fee s*x=fee s*(W*(2*x)) by ring] at cash
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m)) cash

#print axioms walk
#print axioms bound
#print axioms progression
#print axioms unit
#print axioms reach
#print axioms interval
end CollatzConjecture.PowerResidueDescent
