import Collatz.Ledger.PowerPairedBackstep

/-!
# An earlier join that skips one ternary level

For r with 27r+5=128h, go from 1+4h to 1+64h in one join.
This can replace two calls with a bad intermediate index.
-/
namespace CollatzConjecture.PowerPairedBackstep
open PowerPairTransfer (Inv)
open PowerPairedHeight (Early Index factor side side_iff transfer)
open PowerPairedThird (Join)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (zero_line)
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000
variable {P L : ℕ → Prop} {r h k q w : ℕ} {flag : Bool}

theorem skip_labels (i : Inv P) (a : 27*r+5=128*h) :
    (P r ↔ P (1+4*h)) ∧ (P (3*r) ↔ P h) ∧ (P (6*r+1) ↔ P (1+64*h)) := by
  refine ⟨?_,?_,?_⟩
  · refine (turn i (x:=r) (y:=2*((32*h+1)/9)) (by omega) (by omega)).trans ?_
    refine (halves i _).trans ?_
    refine (turn i (y:=2*((8*h+1)/3)) (by omega) (by omega)).trans ?_
    refine (halves i _).trans ?_
    exact turn i (by omega) (by omega)
  · refine (turn i (x:=3*r) (y:=(64*h-1)/3) (by omega) (by omega)).trans ?_
    refine (turn i (y:=32*h) (by omega) (by omega)).trans ?_
    exact zero_line i 5 h
  refine (turn i (x:=6*r+1) (y:=(128*h+1)/3) (by omega) (by omega)).trans ?_
  exact turn i (by omega) (by omega)

/-- Arbitrary licence. Both intermediate-equivalence directions are
ordinary. Only the final implication needs a strict price. -/
theorem skip (i : Inv P) (j : Join P L) (a : 27*r+5=128*h) (l : L r)
    (p : P h) (b : P (1+4*h)) : P (1+64*h) := by
  obtain ⟨x,y,z⟩:=skip_labels i a
  exact z.mp (j _ (by omega) l (x.mpr b) (y.mpr p))

theorem two_levels (i : Inv P) (j : Join P L) (a : 27*r+5=128*h) (l : L r)
    (o : q%2=1) (s : 4*h=4^k*(factor flag*q))
    (p : P q) (b : P (side flag (3^k*q))) : P (side flag (3^(k+2)*q)) := by
  have g:=(side_iff i o flag k).mpr b
  rw [←s] at g
  have e : P h := by
    apply (zero_line i 2 h).mp
    change P (4*h)
    rw [s,show (4:ℕ)=2^2 by decide,←pow_mul,zero_line i]
    cases flag
    · exact (halves i _).mpr p
    exact (zero_line i 2 q).mpr p
  apply (side_iff i o flag (k+2)).mp
  rw [show 4^(k+2)*(factor flag*q)=16*(4^k*(factor flag*q)) by ring,←s,
      show 16*(4*h)=64*h by omega]
  exact skip i j a l e g

/-- Bypass the top reverse slot in either residue. -/
theorem by_trit (i : Inv P) (e : Early P w) (o : q%2=1) (p : P q)
    (a : P (9*q+1)) (s : q%9=1 ∨ q%27=7) (l : 64*q<9*w+1) : P (9*q) := by
  rcases s with g|g
  · have d : Index true 1 q ((64*q-1)/9) := by
      change 9*((64*q-1)/9)+1=16*(4*q)
      omega
    have v : P (3*q) := by
      apply (PowerRayTernary.oddStep i (by omega)).mpr
      rwa [show 1+3*(3*q)=9*q+1 by omega]
    exact transfer i e o d (by omega) p v
  have j : Join P (fun r => r<w) := e
  exact two_levels (flag:=true) (k:=0) (h:=q) (r:=(128*q-5)/27)
    i j (by omega) (by change (128*q-5)/27<w;omega) o (by simp [factor]) p (by simpa [side] using p)

#print axioms skip_labels
#print axioms skip
#print axioms two_levels
#print axioms by_trit
end CollatzConjecture.PowerPairedBackstep
