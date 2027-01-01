import Collatz.Ledger.PowerSignedClock
import Collatz.Ledger.PowerLeftFocus

/-!
# Legal signed comparisons under a strict left prefix

The grade of every call is checked by its index on the selected
left ray. At s = 40+k the two legal positions for t are that
t+1 is divisible by 3^s or t+2 is divisible by 3^(s+1).
Both give the same positive comparison, for t even.
-/
namespace CollatzConjecture.PowerSignedHome
open PowerCofactorJoins (A b_cycle)
open PowerLeftWalk (edge)
open PowerLeftFocus (Prior)
open PowerSignedClock (Place)
open PowerRayTernary (oddStep)
open Row314TowerZero (minus_line)
open Row314CriticalTransfer (Inv)
set_option maxHeartbeats 5200000
set_option maxRecDepth 48000

variable {P : ℕ → Prop} {V k x t n a s j : ℕ}

def H (P : ℕ → Prop) (s x : ℕ) := P (3^(s+2)*x-1)

theorem first (i : Inv P) (p : 0 < x) :
    H P (40+k) x ↔ P (A (3^k*(4*x))) := by
  have e:=PowerLeftRay.first_clock (by positivity : 0<3^k*(4*x))
  have m:=PowerLeftRay.iterate i 40 (A (3^k*(4*x)))
  rw [show (shortcutStep^[40]) (A (3^k*(4*x)))=3^40*(3^k*(4*x))-1 by omega] at m
  have u:=minus_line i 2 (3^(40+k)*x) (by positivity)
  rw [show 2^2*(3^(40+k)*x)=3^40*(3^k*(4*x)) by ring,
    show 3^2*(3^(40+k)*x)=3^(40+k+2)*x by ring] at u
  exact u.symm.trans m.symm

theorem twice (i : Inv P) (l : Prior P k V) (p : 0<x) (b : 9*x<V) :
    H P (40+k) (2*x) ↔ H P (40+k) x := by
  have a:=l (8*x) (by omega) (by omega)
  have c:=l (9*x) (by omega) b
  unfold edge at a c
  rw [mul_left_comm] at a c
  have f:=PowerCofactorJoins.first i (by positivity) a
  have g:=PowerCofactorJoins.first i (by positivity) c
  have h:=b_cycle i (by positivity : 0<3^k*x)
  have w:=PowerCofactorJoins.a_cycle i (by positivity : 0<3*(3^k*x))
  have y:=PowerCofactorJoins.a_cycle i (by positivity : 0<2*(3^k*x))
  rw [mul_left_comm 2 3] at w
  norm_num [←Nat.mul_assoc] at w y
  rw [first i (by omega),first i p,show 3^k*(4*(2*x))=8*(3^k*x) by ring,
    show 3^k*(4*x)=4*(3^k*x) by ring]
  exact f.symm.trans (h.symm.trans (g.trans (by simpa only [mul_assoc] using w.trans y)))

theorem triple (i : Inv P) (l : Prior P k V) (p : 0<x) (b : 9*x<V) :
    H P (40+k) (3*x) ↔ H P (40+k) x := by
  refine Iff.trans ?_ (twice i l p b)
  unfold H
  rw [mul_left_comm (3^_) 3,mul_left_comm (3^_) 2]
  exact (minus_line i 1 _ (by positivity)).symm

theorem scale (i : Inv P) (l : Prior P k V) (p : 0<x)
    (m : a=2 ∨ a=3) (j : ℕ) (b : 9*(a^j*x)<V) :
    H P (40+k) (a^j*x) ↔ H P (40+k) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc] at b ⊢
    have g : 9*(a^j*x)<V :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 9 (Nat.le_mul_of_pos_left _ (by omega : 0<a))) b
    refine Iff.trans ?_ (ih g)
    rcases m with rfl|rfl
    · exact twice i l (by positivity) g
    exact triple i l (by positivity) g

theorem height (i : Inv P) (l : Prior P k V) (p : 0<x)
    (a : 40+k+2 ≤ n) (b : 9*(3^(n-(40+k+2))*x)<V) :
    P (3^n*x-1) ↔ H P (40+k) x := by
  have m:=scale i l p (.inr rfl) (n-(40+k+2)) b
  unfold H at m
  rwa [←mul_assoc,←pow_add,Nat.add_sub_of_le a] at m

theorem step (i : Inv P) (l : Prior P k V) (c : 3^(40+k) ∣ x+1) (b : x+1<V) :
    P x ↔ P (9*x+4) := by
  obtain ⟨u,e⟩:=c
  have g : 0 < u := by
    by_contra! no
    rw [show u=0 by omega,mul_zero] at e
    omega
  have r : u<V :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left u (by positivity : 0<3^(40+k))) (e ▸ b)
  rw [pow_add,mul_assoc] at e
  exact (PowerLeftRay.pair i (by positivity) e).mp (l u g r)

theorem letter (i : Inv P) (l : Prior P k V) (o : t%2=0)
    (g : Place (40+k) t) (b : t+2<V) : P t ↔ P (1+3*t) := by
  rcases g with h|h
  · have q:=oddStep i (by omega : (1+3*t)%2=1)
    rw [show 1+3*(1+3*t)=9*t+4 by omega] at q
    exact (step i l h (by omega)).trans q.symm
  obtain ⟨v,h⟩:=h
  rw [pow_succ',Nat.mul_assoc] at h
  let z:=3^(40+k)*v-1
  have e : z+1=3^(40+k)*v := by unfold z;omega
  have q:=oddStep i (by omega : z%2=1)
  rw [show 1+3*z=t by omega] at q
  rw [show 1+3*t=9*z+4 by omega]
  exact q.symm.trans (step i l ⟨v,e⟩ (by omega))

#print axioms twice
#print axioms triple
#print axioms scale
#print axioms height
#print axioms letter
end CollatzConjecture.PowerSignedHome
