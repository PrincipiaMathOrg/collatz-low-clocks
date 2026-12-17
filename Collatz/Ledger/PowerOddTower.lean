import Collatz.Ledger.Row314TowerZero

/-!
# The remaining odd test at its true tower height

For t fixed, factor 122+243t as 2^k v with v odd. Follow the two
minus-one orbits for k steps. Their labels agree automatically on
one of the two odd residues. The other is an affine comparison on
a single w with both its dyadic and ternary addresses recorded.
-/
namespace CollatzConjecture.PowerOddTower
open Row314CriticalTransfer (Inv)
open Row314TowerZero (minus_line)
open OneFamilyRetainedSource (step_eq step_odd)
set_option maxHeartbeats 52000000
set_option maxRecDepth 72000
set_option exponentiation.threshold 8192

def Test (P : ℕ → Prop) (t : ℕ) := P (365+729*t) ↔ P (1097+2187*t)
def Pair (P : ℕ → Prop) (z : ℕ) := P (z-1) ↔ P (3*z-1)
def Last (P : ℕ → Prop) (w : ℕ) := P w ↔ P (9*w+2)

def Ticket (t w : ℕ) :=
  ∃ h v : ℕ, 0<h ∧ 0<v ∧ v%2=1 ∧ 2^h*v=244+486*t ∧ 3^h*v=4*w+1

variable {t z v k w : ℕ} {P : ℕ → Prop}

theorem strip (p : 0<z) : ∃ k v : ℕ, z=2^k*v ∧ 0<v ∧ v%2=1 := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    by_cases d : z%2=0
    · obtain ⟨k,v,e,a,b⟩:=ih (z/2) (by omega) (by omega)
      exact ⟨k+1,v,by rw [pow_succ',Nat.mul_assoc,←e];omega,a,b⟩
    exact ⟨0,z,by simp,p,by omega⟩

theorem tower (inv : Inv P) (pos : 0<v) (e : 122+243*t=2^k*v) :
    Test P t ↔ Pair P (3^(k+1)*v) := by
  have a:=minus_line inv k (3*v) (by omega)
  have b:=minus_line inv k (9*v) (by omega)
  rw [Nat.mul_left_comm (2^k),←e,Nat.mul_left_comm (3^k)] at a b
  unfold Test Pair
  rw [pow_succ',Nat.mul_assoc]
  rw [show 3*(122+243*t)-1=365+729*t by omega] at a
  rw [show 9*(122+243*t)-1=1097+2187*t by omega,
    show 9*(3^k*v)=3*(3*(3^k*v)) by omega] at b
  exact iff_congr a b

theorem halves (inv : Inv P) (a : ℕ) : P (2*a) ↔ P a := by
  have p:=inv (2*a)
  rw [step_eq,ite_eq_left (by omega),show 2*a/2=a by omega] at p
  exact p

theorem free (inv : Inv P) (w : ℕ) : Pair P (4*w+3) := by
  have l:=(halves inv (2*w+1)).trans (inv (2*w+1))
  rw [step_odd (by omega),show (3*(2*w+1)+1)/2=3*w+2 by omega] at l
  have r:=(halves inv (2*(3*w+2))).trans (halves inv (3*w+2))
  unfold Pair
  rw [show 4*w+3-1=2*(2*w+1) by omega,
    show 3*(4*w+3)-1=2*(2*(3*w+2)) by omega]
  exact l.trans r.symm

theorem last (inv : Inv P) (w : ℕ) : Pair P (4*w+1) ↔ Last P w := by
  have l:=(halves inv (2*w)).trans (halves inv w)
  have r:=(halves inv (6*w+1)).trans (inv (6*w+1))
  rw [step_odd (by omega),show (3*(6*w+1)+1)/2=9*w+2 by omega] at r
  unfold Pair
  rw [show 4*w+1-1=2*(2*w) by omega,
    show 3*(4*w+1)-1=2*(6*w+1) by omega]
  exact iff_congr l r

theorem odd3 (k : ℕ) (odd : v%2=1) : 3^k*v%2=1 := by
  induction k with
  | zero => simpa using odd
  | succ k ih => rw [pow_succ',Nat.mul_assoc];omega

theorem failure (inv : Inv P) (miss : ¬Test P t) : ∃ w, Ticket t w ∧ ¬Last P w := by
  obtain ⟨k,v,e,pos,odd⟩:=strip (show 0<122+243*t by omega)
  have m : ¬Pair P (3^(k+1)*v) := fun p => miss ((tower inv pos e).mpr p)
  have o:=odd3 (k+1) odd
  let w:=3^(k+1)*v/4
  rcases (show 3^(k+1)*v=4*w+1 ∨ 3^(k+1)*v=4*w+3 by unfold w;omega) with a|b
  · rw [a] at m
    refine ⟨w,⟨k+1,v,by omega,pos,odd,?_,a⟩,fun l => m ((last inv w).mpr l)⟩
    rw [pow_succ',Nat.mul_assoc,←e]
    omega
  rw [b] at m
  exact (m (free inv w)).elim

theorem at_ticket (inv : Inv P) (hit : Ticket t w) : Test P t ↔ Last P w := by
  obtain ⟨h,v,hp,pos,odd,e,b⟩:=hit
  obtain ⟨k,rfl⟩ : ∃ k,h=k+1 := ⟨h-1,by omega⟩
  rw [pow_succ',Nat.mul_assoc] at e
  have eq:=tower (t:=t) (k:=k) inv pos (by omega)
  rw [b] at eq
  exact eq.trans (last inv w)

theorem residue (hit : Ticket t w) : w%3=2 ∧ 0<w := by
  obtain ⟨h,v,hp,_,_,_,b⟩:=hit
  obtain ⟨k,rfl⟩ : ∃ k,h=k+1 := ⟨h-1,by omega⟩
  rw [pow_succ',Nat.mul_assoc] at b
  omega

theorem height_one (a : ℕ) : Ticket (3+4*a) (638+729*a) := by
  refine ⟨1,851+972*a,by decide,by omega,by omega,?_,?_⟩ <;> norm_num <;> omega

#print axioms strip
#print axioms tower
#print axioms halves
#print axioms free
#print axioms last
#print axioms odd3
#print axioms failure
#print axioms at_ticket
#print axioms residue
#print axioms height_one
end CollatzConjecture.PowerOddTower
