import Collatz.Community.Ledger.Row314Eleven
import Collatz.Community.Ledger.Row314TernarySpan
import Collatz.Community.Ledger.Row314PhaseCut

namespace CollatzConjecture.Row314ShortPhase
open Row314CriticalOriginal (L old original_buyer)
open Row314CriticalTransfer (Inv Active Valid)
open Row314PositiveFloor (Pool)
open Row314CostedPointed (K)
open Row314Eleven (C shift shift_one)
open Row314TowerZero (zero_line minus_line)
open Row314BasinMinimum (Along)
open Row314OrbitRank (Origin)
open Row314UnitCore (lift_to_unit)
open Row314JointUnit (near_bound)
open Row314UnitContacts (near29 near40 price29)
open Row314Ray29Transfer (B)
open Row314Ray40Price (buyer)
open Row314CertifiedBudgetRank (Supports)
set_option maxRecDepth 72000
set_option maxHeartbeats 47000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b n m R x w z t : ℕ}

def Four (x z : ℕ) : Prop := z=x-1 ∨ z=x ∨ z=1+x ∨ z=2+x

theorem middle (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(C*(6*w)) ≤ R) : P (3^71*w) ↔ P (3^60*w) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases odd : w%2=1
    · have h := shift_one inv pool (by omega : 0 < 3*w)
        (by rw [show 2*(3*w)=6*w by omega];exact cash)
      rw [←Nat.mul_assoc (3^71),←Nat.mul_assoc (3^60),←pow_succ,←pow_succ] at h
      exact (Row314TernarySpan.odd_arm inv odd 71).trans
        (h.trans (Row314TernarySpan.odd_arm inv odd 60).symm)
    obtain ⟨v,h⟩ : ∃ v, w=2*v := ⟨w/2,by omega⟩
    have lt : v < w := by omega
    have a := ih v lt (by omega)
      ((Nat.mul_le_mul_left K (Nat.mul_le_mul_left C (by omega : 6*v ≤ 6*w))).trans cash)
    rw [h,Nat.mul_left_comm (3^71) 2,Nat.mul_left_comm (3^60) 2]
    exact (zero_line inv 1 (3^71*v)).trans (a.trans (zero_line inv 1 (3^60*v)).symm)

/-- The four inputs may finish at different units. -/
theorem drop (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(C*(6*w)) ≤ R) (atZ : Four (3^71*w) z) :
    ∃ u, 0 < u ∧ u%3≠0 ∧ 2*u ≤ 3^61*w+1 ∧ (P z ↔ P u) := by
  rcases atZ with rfl|rfl|rfl|rfl
  · obtain ⟨u,p,v,l,h⟩ := lift_to_unit inv (by norm_num <;> omega : 0 < 2^71*w-1)
    exact ⟨u,p,v,by norm_num at l ⊢ <;> omega,(minus_line inv 71 w wp).symm.trans h⟩
  · obtain ⟨u,p,v,l,h⟩ := lift_to_unit inv (show 0 < 3^60*w by positivity)
    exact ⟨u,p,v,by norm_num at l ⊢ <;> omega,(middle inv pool wp cash).trans h⟩
  · have s := shift_one inv pool wp
      ((Nat.mul_le_mul_left K (Nat.mul_le_mul_left C (by omega : 2*w ≤ 6*w))).trans cash)
    exact ⟨1+3^60*w,by omega,by norm_num <;> omega,by norm_num <;> omega,s⟩
  have s := shift inv pool wp
    ((Nat.mul_le_mul_left K (Nat.mul_le_mul_left C (by omega : w ≤ 6*w))).trans cash)
  exact ⟨2+3^60*w,by omega,by norm_num <;> omega,by norm_num <;> omega,s⟩

def Room (r g : ℕ) := r ≤ 118097 ∧ C*6*r ≤ 2^30*g*3^71

instance (r g : ℕ) : Decidable (Room r g) := by unfold Room;infer_instance

theorem rates : Room 29839 136 ∧ Room 118097 1515 := by decide +kernel

theorem earlier {r g : ℕ} (inv : Inv P) (pool : Pool P R) (fit : L*(g*m) ≤ R)
    (rate : Room r g) (p : 0 < x) (le : x ≤ r*m) (dv : 3^71 ∣ x) (hit : Four x z) :
    ∃ u, 0 < u ∧ u%3≠0 ∧ u < m ∧ (P z ↔ P u) := by
  obtain ⟨w,rfl⟩ := dv
  have wp : 0 < w := Nat.pos_of_ne_zero (by intro q;rw [q,mul_zero] at p;omega)
  have cash : K*(C*(6*w)) ≤ R := by
    apply le_trans _ fit
    rw [L,Nat.mul_assoc K]
    apply Nat.mul_le_mul_left
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 3^71 by decide +kernel)
    calc
      _ = C*6*(3^71*w) := by ring
      _ ≤ C*6*(r*m) := Nat.mul_le_mul_left _ le
      _ = C*6*r*m := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2^30*g*3^71*m := Nat.mul_le_mul_right _ rate.2
      _ = _ := by ring
  obtain ⟨u,a,c,h,label⟩ := drop inv pool wp cash hit
  have limit := le.trans (Nat.mul_le_mul_right _ rate.1)
  exact ⟨u,a,c,by norm_num at limit h <;> omega,label⟩

def Clear (b n r : ℕ) : Prop :=
  ∀ x z, 0 < x → x ≤ r*n → 3^71 ∣ x → Four x z → ¬Along old b n z

theorem clear {r g : ℕ} (q : Origin old b n) (rate : Room r g)
    (fit : L*(g*n) ≤ old b) : Clear b n r := by
  obtain ⟨P,inv,pool,_,f⟩ := q.obstruction
  intro x z p l dv hit e
  obtain ⟨u,a,v,lt,label⟩ := earlier inv pool fit rate p l dv hit
  exact f.differs ((e P inv pool).trans (label.trans (f.prior u a v lt)))

theorem on29 (q : Origin old (B t) n) : Clear (B t) n 29839 := by
  apply clear q rates.1
  rw [price29]
  exact Nat.mul_le_mul_left _ (near_bound q (near29 t)).le

theorem on40 (q : Origin old (buyer t) n) : Clear (buyer t) n 118097 := by
  apply clear q rates.2
  rw [original_buyer]
  exact Nat.mul_le_mul_left _ (near_bound q (near40 t)).le

theorem support {r : ℕ} (v : Valid b) (free : ∀ n, Origin old b n → Clear b n r)
    (meet : ∀ n, Origin old b n → ∃ x z, 0<x ∧ x≤r*n ∧ 3^71 ∣ x ∧ Four x z ∧ Along old b n z) :
    Supports old b (old b) := by
  intro P inv low
  by_contra bad
  obtain ⟨n,q,_⟩ := Row314OrbitRank.assigned (show Active old b from ⟨v,P,inv,low,bad⟩)
  obtain ⟨x,z,p,l,d,h,e⟩ := meet n q
  exact free n q x z p l d h e

theorem exit29 (p : 0 < x) (le : x ≤ 29839*Row314Ray29Window.y t)
    (dv : 3^71 ∣ x) (hit : Four x z) (e : Along old (B t) (Row314Ray29Window.x t) z) :
    Row314Ray29Window.Exit t (Row314Ray29Window.y t) := by
  have inv := Row314BasinMinimum.inv old (B t) (Row314Ray29Window.x t)
  have pool : Pool (Along old (B t) (Row314Ray29Window.x t)) (old (B t)) :=
    Row314BasinMinimum.below old (B t) (Row314Ray29Window.x t)
  have fit : L*(136*Row314Ray29Window.y t) ≤ old (B t) := by
    rw [price29]
    apply Nat.mul_le_mul_left
    have := (Row314Ray29Window.exact_size t).2.2.2.2.2.2.1
    omega
  obtain ⟨u,a,c,h,label⟩ := earlier inv pool fit rates.1 p le dv hit
  exact ⟨u,a,c,h.le,Row314BasinMinimum.path_iff.mpr (label.mp e)⟩

#print axioms middle
#print axioms drop
#print axioms rates
#print axioms earlier
#print axioms clear
#print axioms on29
#print axioms on40
#print axioms support
#print axioms exit29
end CollatzConjecture.Row314ShortPhase
