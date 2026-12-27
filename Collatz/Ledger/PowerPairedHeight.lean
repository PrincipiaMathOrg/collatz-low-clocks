import Collatz.Ledger.PowerInteriorBoundary

/-!
# Two-premise calls at arbitrary ternary heights

For the 17 December S46 problem, see Principia n-c3a31eb570.
One call can transfer a label from n/3 to n, or from 2(n/3)+1
to 2n+1. It uses a second label at a ternary cofactor of n.
The price of this call is tested against the least missing middle.
-/

namespace CollatzConjecture.PowerPairedHeight
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerRayUniversal (transport two)
open PowerRayTernary (oddStep)
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

def Early (P : ℕ → Prop) (w : ℕ) :=
  ∀ r, r%2=1 → r<w → P r → P (3*r) → P (6*r+1)

def factor (b : Bool) : ℕ := if b then 4 else 2
def side (b : Bool) (x : ℕ) := if b then x else 2*x+1

def Index (b : Bool) (k u r : ℕ) :=
  9*r+1 = 4^(k+1)*(factor b*u)

variable {P : ℕ → Prop} {m n k u r w : ℕ} {b : Bool}

theorem Index.mod_four (e : Index b k u r) : r%4=3 := by
  unfold Index at e
  rw [pow_succ',Nat.mul_assoc] at e
  omega

theorem odd_three (h : u%2=1) (k : ℕ) : (3^k*u)%2=1 := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ',Nat.mul_assoc]; omega

theorem side_iff (i : Inv P) (h : u%2=1) (b : Bool) (k : ℕ) :
    P (1+4^k*(factor b*u)) ↔ P (side b (3^k*u)) := by
  rw [transport i, mul_left_comm (3^k) (factor b)]
  cases b
  · simp only [factor,side, Bool.false_eq_true, ite_false]
    rw [Nat.add_comm]
  exact (two i _).trans (oddStep i (odd_three h k)).symm

theorem labels (i : Inv P) (h : u%2=1) (e : Index b k u r) :
    (P (3*r) ↔ P u) ∧ (P r ↔ P (side b (3^k*u))) ∧
    (P (6*r+1) ↔ P (side b (3^(k+1)*u))) := by
  have o:=e.mod_four
  unfold Index at e
  have f:=e
  rw [pow_succ',Nat.mul_assoc] at f
  refine ⟨?_,?_,?_⟩
  · rw [oddStep i (show (3*r)%2=1 by omega),show 1+3*(3*r)=9*r+1 by omega,e]
    have a : P (4^(k+1)*(factor b*u)) ↔ P (factor b*u) := by
      rw [show (4:ℕ) = 2^2 by decide,←pow_mul]
      exact Row314TowerZero.zero_line i _ _
    apply a.trans
    cases b
    · exact halves i _
    change P (4*u) ↔ P u
    rw [show 4*u=2*(2*u) by omega]
    exact (halves i _).trans (halves i _)
  · have a:=turn i (x:=r) (y:=(3*r+1)/2) (by omega) (by omega)
    have c:=turn i (x:=(3*r+1)/2) (y:=1+4^k*(factor b*u)) (by omega) (by omega)
    exact a.trans (c.trans (side_iff i h b k))
  exact (turn i (by omega) (by omega)).trans (side_iff i h b (k+1))

theorem transfer (i : Inv P) (p : Early P w) (h : u%2=1) (e : Index b k u r)
    (l : r<w) (a : P u) (c : P (side b (3^k*u))) : P (side b (3^(k+1)*u)) := by
  obtain ⟨s,t,v⟩:=labels i h e
  have o:=e.mod_four
  exact v.mp (p r (by omega) l (t.mpr c) (s.mpr a))

theorem missing_iff (i : Inv P) (h : u%2=1) (e : Index b k u r) :
    Missing P r ↔ P u ∧ P (side b (3^k*u)) ∧ ¬P (side b (3^(k+1)*u)) := by
  obtain ⟨s,t,v⟩:=labels i h e
  have o:=e.mod_four
  exact ⟨fun a => ⟨s.mp a.last,t.mp a.start,fun g => a.middle (v.mpr g)⟩,
    fun a => ⟨by omega,t.mpr a.2.1,fun g => a.2.2 (v.mp g),s.mpr a.1⟩⟩

theorem small (hi : 7 ≤ m) (h : u%2=1) (z : m=3^(k+1)*u) (b : Bool) :
    (0<u ∧ u < m) ∧ 0<side b (3^k*u) ∧ side b (3^k*u) < m := by
  have l : u ≤ 3^k*u := Nat.le_mul_of_pos_left _ (by positivity)
  rw [pow_succ',Nat.mul_assoc] at z
  unfold side
  split <;> omega

/-- No smaller index of this form remains at the first failure. -/
def Budget (m w : ℕ) := ∀ b k u r, u%2=1 → m=3^(k+1)*u → Index b k u r → w ≤ r

theorem budget (i : Inv P) (f : First P m) (p : Early P w) : Budget m w := by
  intro b k u r h z e
  by_contra! l
  obtain ⟨⟨a,c⟩,v,t⟩:=small (PowerTriplingBand.large i f) h z b
  have g:=transfer i p h e l (f.earlier _ a c) (f.earlier _ v t)
  rw [← z] at g
  cases b
  · exact PowerSixTriple.double_bad i f g
  exact f.missing g

structure Allowed (m w : ℕ) : Prop where
  odd : w%2=1
  lower : m ≤ 6*w+1
  upper : w ≤ 144*m
  seven : m%12=7 → m=6*w+1
  short : m%96=27 → 16*w ≤ 3*m-1
  cost : Budget m w

/-- Choose the least witness for the same predicate used in both premises.
    The 144 bound here uses the kernel-checked PowerShortWitness tree. -/
theorem select (i : Inv P) (f : First P m) :
    ∃ w, Allowed m w ∧ Missing P w ∧ Early P w := by
  classical
  obtain ⟨v,a,g⟩:=PowerShortWitness.witness i f
  have ex : ∃ r, Missing P r := ⟨v,g⟩
  let w:=Nat.find ex
  have s : Missing P w:=Nat.find_spec ex
  have q : ∀ r, Missing P r → w≤r:=fun _ => Nat.find_min' ex
  have p : Early P w := by
    intro r o l x y
    by_contra no
    exact (q r ⟨o,x,no,y⟩).not_gt l
  have hi:=PowerTriplingBand.large i f
  have lo : m ≤ 6*w+1 := le_of_not_gt fun h => s.middle (f.earlier _ (by omega) h)
  refine ⟨w,⟨s.odd,lo,(q v g).trans a.upper,?_,?_,budget i f p⟩,s,p⟩
  · intro e
    have z:=q (m/6) ⟨by omega,f.earlier _ (by omega) (by omega),
      by rw [show 6*(m/6)+1=m by omega]; exact f.missing,f.earlier _ (by omega) (by omega)⟩
    omega
  intro e
  have no:=(PowerTriplingBand.second i f (by omega)).2.2.1
  unfold PowerTriplingBand.next at no
  have z:=q ((3*m-1)/16) ⟨by omega,f.earlier _ (by omega) (by omega),
    by rw [show 6*((3*m-1)/16)+1=(9*m+5)/8 by omega]; exact no,
    f.earlier _ (by omega) (by omega)⟩
  omega

#print axioms Index.mod_four
#print axioms odd_three
#print axioms side_iff
#print axioms labels
#print axioms transfer
#print axioms missing_iff
#print axioms small
#print axioms budget
#print axioms select
end CollatzConjecture.PowerPairedHeight
