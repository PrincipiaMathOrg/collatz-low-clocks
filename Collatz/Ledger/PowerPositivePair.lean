import Collatz.Ledger.PowerUnitFee
import Collatz.Ledger.PowerTwinBlocks

/-!
# A positive two-cycle followed by a signed comparison

The two arms become 2+4^t w and 1+4^t w. They return together t
times, but to consecutive values. After the return, use the raw
unit on one side and the signed progression on the other.
-/
namespace CollatzConjecture.PowerPositivePair
open PowerLeftFocus (Prior cost toll strict_iff)
open PowerLeftWalk (edge)
open PowerSignedClock (Clock)
open PowerUnitFee (fee individual adjacent_of adjacent)
open PowerRayUnit (powers)
open PowerRayUniversal (transport)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open PowerTwinBlocks (Triple)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
set_option maxRecDepth 60000
set_option maxHeartbeats 6500000

variable {P : ℕ → Prop} {V k n m u w t x a b : ℕ}

theorem two (i : Inv P) (t w : ℕ) :
    P (2+4^t*w) ↔ P (2+3^t*w) := by
  induction t generalizing w with
  | zero => simp
  | succ t ih =>
    have r (d : ℕ) : P (2+4*d) ↔ P (2+3*d) := by
      rw [show 2+4*d=2*(1+2*d) by omega]
      exact (halves i _).trans (turn i (by omega) (by omega))
    rw [pow_succ' 4,mul_assoc,r,mul_left_comm 3,ih]
    rw [show 3^t*(3*w)=3^(t+1)*w by ring]

theorem four (i : Inv P) (e : 9*n=21+16*m) :
    (P (n-1) ↔ P (9*(n-1)+4)) ↔ (P (2+m) ↔ P (1+m)) := by
  let d:=(n-13)/16
  have z : n=13+16*d := by unfold d;omega
  have r : m=6+9*d := by omega
  have h:=powers i 2 (3+4*d)
  have g:=powers i 4 (1+m)
  have f:=turn i (x:=3+4*d) (y:=5+6*d) (by omega) (by omega)
  have j:=turn i (x:=5+6*d) (y:=2+m) (by omega) (by omega)
  rw [show n-1=2^2*(3+4*d) by omega,show 9*(2^2*(3+4*d))+4=2^4*(1+m) by omega]
  exact iff_congr (h.trans (f.trans j)) g

theorem pair (i : Inv P) (p : 0<u)
    (e : 3^(40+k+2)*u=21+16*(4^t*w)) :
    Q P (edge k u) ↔ (P (2+3^t*w) ↔ P (2+3^t*w-1)) := by
  let n:=3^(40+k)*u
  have d : 9*n=21+16*(4^t*w) := by
    rwa [show 9*n=3^(40+k+2)*u by unfold n;ring]
  have z : n-1+1=3^40*(3^k*u) := by
    rw [Nat.sub_add_cancel (show 0<n by unfold n;positivity)]
    unfold n
    rw [pow_add,mul_assoc]
  rw [edge,PowerLeftRay.pair i (by positivity) z,four i d]
  have f:=transport i t w
  exact iff_congr (two i _ _) (by rwa [show 2+3^t*w-1=1+3^t*w by omega])

structure Fits (k u t w a x : ℕ) : Prop where
  entry : 3^(40+k+2)*u=21+16*(4^t*w)
  time : 0<t
  exitEq : 2+3^t*w=2^(40+k+2+a)*x
  scale : 9*(2^a*x)<u

theorem Fits.unit (e : Fits k u t w a x) : x%3≠0 := by
  intro z
  have a₁ : 3 ∣ 3^t*w := dvd_mul_of_dvd_left (dvd_pow_self 3 e.time.ne') w
  have a₂ : 3 ∣ 2+3^t*w := by
    rw [e.exitEq]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero z) _
  omega

theorem discount (p : 0<u) (e : Fits k u t w a x) (f : fee (40+k)*x<u) :
    cost k u < toll k u := by
  apply (strict_iff k p).mpr
  intro P i l
  exact (pair i p e.entry).mpr (adjacent i l e.unit f e.scale e.exitEq)

theorem actual (p : 0<u) (e : Fits k u t w a x)
    (c : Clock (40+k) x b) (f : 9*4^b*x<u) : cost k u < toll k u := by
  have g:=e.unit
  apply (strict_iff k p).mpr
  intro P i l
  exact (pair i p e.entry).mpr (adjacent_of i l (by omega)
    (individual i l (by omega) c f) e.scale e.exitEq)

def Saving (k u : ℕ) := ∃ t w a x, Fits k u t w a x ∧
  (fee (40+k)*x<u ∨ ∃ b, Clock (40+k) x b ∧ 9*4^b*x<u)

theorem paid (p : 0<u) (e : Saving k u) : cost k u < toll k u := by
  obtain ⟨t,w,a,x,g,f|⟨b,c,f⟩⟩:=e
  · exact discount p g f
  exact actual p g c f

theorem criterion (k : ℕ) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ u, 0 < u → ¬27 ∣ u → (∀ v, u=2*v → ¬Triple (3^k*v)) → ¬Saving k u →
      cost k u < toll k u := by
  rw [PowerTwinBlocks.left_iff k]
  refine ⟨fun g u p h z _ => g u p h z,?_⟩
  intro g u p h z
  by_cases e : Saving k u
  · exact paid p e
  exact g u p h z e

#print axioms two
#print axioms pair
#print axioms discount
#print axioms actual
#print axioms criterion
end CollatzConjecture.PowerPositivePair
