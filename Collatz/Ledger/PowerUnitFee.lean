import Collatz.Ledger.PowerSignedHome

/-!
# A linear budget for moving a unit to the signed progression

The explicit constant is a worst-case ceiling. An individual Clock
can be charged directly. All grants are within the same strict
prefix at the original input.
-/
namespace CollatzConjecture.PowerUnitFee
open PowerSignedClock (Clock limit Good bounded)
open PowerSignedHome (H letter height scale twice)
open PowerLeftFocus (Prior)
open PowerRayUnit (gate powers)
open PowerRayUniversal (transport)
open PowerBoundaryQuartet (halves)
open Row314CriticalTransfer (Inv)
open Row314TowerZero (minus_line)
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000

variable {P : ℕ → Prop} {V k s b x v a t : ℕ}

def fee (s : ℕ) := 9*4^(limit s)

theorem low (s : ℕ) : 9 ≤ fee s :=
  Nat.le_mul_of_pos_right 9 (by positivity)

theorem ordinary (i : Inv P) (h : Good x) : P (x-1) ↔ P (1+3*x) := by
  rcases h with u|u
  · exact gate (j:=4) (r:=3) (b:=3) i (by decide) (by decide +kernel) u
  exact gate (j:=3) (r:=5) (b:=3) i (by decide) (by decide +kernel) u

theorem individual (i : Inv P) (l : Prior P k V) (p : 0<x)
    (c : Clock (40+k) x b) (f : 9*4^b*x<V) : P x ↔ H P (40+k) x := by
  obtain ⟨d,a,h⟩:=c
  have o : 4^b*x%2=0 := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    rw [pow_succ',mul_assoc]
    omega
  have e : 0<4^b*x := by positivity
  rw [mul_assoc] at f
  have t:=letter i l o a (by omega)
  have g:=powers i (2*b) x
  rw [pow_mul,show (2:ℕ)^2=4 by decide] at g
  have w:=transport i b (3*x)
  rw [mul_left_comm (4^_) 3,mul_left_comm (3^_) 3] at w
  have z:=g.symm.trans (t.trans (w.trans (ordinary i h).symm))
  have m : 3^(b-(40+k+2)) ≤ 4^b :=
    le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le b _))
      (Nat.pow_le_pow_left (by decide) _)
  exact z.trans (height i l p d
    (lt_of_le_of_lt (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right x m)) f))

theorem unit (i : Inv P) (l : Prior P k V) (u : x%3≠0) (f : fee (40+k)*x<V) :
    P x ↔ H P (40+k) x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases o : x%2=1
    · obtain ⟨b,w,c⟩:=bounded (40+k) o u
      have e : 9*4^b ≤ fee (40+k) :=
        Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) w)
      exact individual i l (by omega) c (lt_of_le_of_lt (Nat.mul_le_mul_right _ e) f)
    have px : 0<x := by omega
    have p : 0<x/2 := by omega
    have g:=lt_of_le_of_lt (Nat.mul_le_mul_left (fee (40+k)) (Nat.div_le_self x 2)) f
    have a:=ih (x/2) (by omega) (by omega) g
    have d:=twice i l p (lt_of_le_of_lt (Nat.mul_le_mul_right _ (low _)) g)
    have j:=(halves i _).trans (a.trans d.symm)
    rwa [show 2*(x/2)=x by omega] at j

theorem ternary (i : Inv P) (l : Prior P k V) (u : x%3≠0) (f : fee (40+k)*x<V)
    (g : 9*(3^a*x)<V) : P x ↔ P (3^(40+k+2+a)*x-1) := by
  refine (unit i l u f).trans (height i l (by omega) (by omega) ?_).symm
  simpa using g

theorem adjacent_of (i : Inv P) (l : Prior P k V) (p : 0<x)
    (e : P x ↔ H P (40+k) x) (g : 9*(2^a*x)<V)
    (d : v=2^(40+k+2+a)*x) : P v ↔ P (v-1) := by
  rw [d,powers i,pow_add 2,mul_assoc]
  exact e.trans ((scale i l p (.inl rfl) a g).symm.trans
    (minus_line i _ _ (by positivity)).symm)

theorem adjacent (i : Inv P) (l : Prior P k V) (u : x%3≠0) (f : fee (40+k)*x<V)
    (g : 9*(2^a*x)<V) (d : v=2^(40+k+2+a)*x) : P v ↔ P (v-1) :=
  adjacent_of i l (by omega) (unit i l u f) g d

#print axioms individual
#print axioms unit
#print axioms ternary
#print axioms adjacent
end CollatzConjecture.PowerUnitFee
