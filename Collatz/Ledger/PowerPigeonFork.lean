import Collatz.Ledger.PowerPigeonMoving
import Collatz.Ledger.PowerSixAddress
import Collatz.Ledger.PowerSixTriple

/-!
# The first unit forces precisely one discrepancy at each scale

The forced family escapes the moving pigeonhole bound. After the
binary depth, both coefficients are in the same residue, minus one.
-/
namespace CollatzConjecture.PowerPigeon
open PowerPairTransfer (Inv)
open PowerRayUnit (powers)
open PowerSixTriple (lift)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 44000
set_option maxHeartbeats 17000000

variable {P : ℕ → Prop} {x j d : ℕ}

def left (x j : ℕ) := 2*(2^j*x)-1
def right (x j : ℕ) := 3*(2^j*x)-1

theorem either_edge (inv : Inv P) (pos : 0<x) (e : P x) (f : ¬P (3*x)) (p : 0<j) :
    (EqAt P (left x j) ↔ ¬ EqAt P (right x j)) := by
  let u:=2^j*x
  have h : 0<u := by unfold u;positivity
  have a : u%2=0 := Nat.dvd_iff_mod_eq_zero.mp
    (dvd_mul_of_dvd_left (dvd_pow_self 2 p.ne') x)
  have low : P (1+(2*u-1)) := by
    rw [show 1+(2*u-1)=2*u by omega]
    exact (PowerBoundaryQuartet.halves inv _).mpr ((powers inv _ _).mpr e)
  have high : ¬P (1+(3*u-1)) := by
    rw [show 1+(3*u-1)=3*u by omega]
    unfold u
    rw [mul_left_comm,powers inv]
    exact f
  have g := (PowerRayTernary.oddStep inv (x:=2*u-1) (by omega)).symm.trans
    ((lift inv h).trans (PowerRayTernary.oddStep inv (x:=3*u-1) (by omega)))
  change (P (1+(2*u-1)) ↔ P (1+3*(2*u-1))) ↔ ¬ (P (1+(3*u-1)) ↔ P (1+3*(3*u-1)))
  tauto

theorem forced_fork (bad : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ x, x%8=5 ∧ ReachesOne x ∧ ¬ ReachesOne (3*x) ∧ ∀ j, 0<j →
      (EqAt ReachesOne (left x j) ↔ ¬EqAt ReachesOne (right x j)) := by
  have o : ReachesOne 1 := ⟨0,rfl⟩
  obtain ⟨n,p,t,_⟩:=PowerSixTree.forced bad
  obtain ⟨y,k,a,_,l⟩:=Row314UnitCore.lift_to_unit invariant (by omega : 0<n)
  obtain ⟨m,_,f⟩:=Row314UnitCore.minimum k a (fun z => t (l.mpr (z.mpr o)))
  obtain ⟨x,r,_,_,_,h,v,_⟩:=PowerSixAddress.first invariant f
  have no : ¬ReachesOne (3*x) := fun w=>f.differs (iff_of_true (v.mp w) o)
  exact ⟨x,r,h.mpr o,no,fun _ b=>either_edge invariant (by omega) (h.mpr o) no b⟩

theorem residue {n : ℕ} (p : 0<n) (h : 2^d ∣ n) : (n-1)%2^d=2^d-1 := by
  have low : 0 < 2^d := by positivity
  have t : n-1+1 ≡ 2^d-1+1 [MOD 2^d] := by
    rw [Nat.sub_add_cancel p,Nat.sub_add_cancel low]
    exact (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm
  exact Eq.trans (Nat.ModEq.add_right_cancel' 1 t) (Nat.mod_eq_of_lt (by omega))

theorem singular (p : 0<x) (l : d≤j) :
    left x j%2^d=2^d-1 ∧ right x j%2^d=2^d-1 := by
  have v : 2^d ∣ 2^j*x := dvd_mul_of_dvd_left (pow_dvd_pow _ l) x
  exact ⟨residue (by positivity) (dvd_mul_of_dvd_right v 2),
         residue (by positivity) (dvd_mul_of_dvd_right v 3)⟩

#print axioms either_edge
#print axioms forced_fork
#print axioms singular
end CollatzConjecture.PowerPigeon
