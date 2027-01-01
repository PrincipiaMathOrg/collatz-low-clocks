import Collatz.Community.Ledger.Row314RelayElevate
import Collatz.Community.Ledger.Row314RelayDrop

/-!
Two odd addresses a with the same 72-step images at a + 2^72 v.
Use one implication at each address. Their combination supplies
the complete trit level 27 at once.
-/
namespace CollatzConjecture.Row314RelayLow
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE exchange to_two)
open Row314RelayInterval (contact)
open Row314RelayElevate (Stable identify)
open Row314RelayDrop (Down)
open Row314RelayPositive (twice)
set_option maxHeartbeats 10500000
set_option maxRecDepth 42000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {u x v : ℕ}

def A (v : ℕ) := 1627+4722366482869645213696*v
def Z (v : ℕ) := 1957+4722366482869645213696*v
def Seeds (P : ℕ → Prop) :=
  (∀ v, F P (A v) → F P (6*A v)) ∧
  (∀ v, F P (6*Z v) → F P (Z v))

def Common (P : ℕ → Prop) (x v : ℕ) :=
  (F P x ↔ F P (2*(3^27*v))) ∧ (F P (6*x) ↔ F P (3^27*v))

theorem common (i : Inv P)
    (q : P (1+177147*x) ↔ P (2+4052555153018976267*v))
    (r : P (2+1594323*x) ↔ P (1+1350851717672992089*v)) :
    Common P x v := by
  have h:=to_two i (3^27*v)
  rw [show 531441*(3^27*v)=4052555153018976267*v by ring] at h
  have t:=to_two i (3*x)
  rw [show 2*(3*x)=6*x by omega,show 531441*(3*x)=1594323*x by omega] at t
  refine ⟨q.trans h.symm,t.trans (r.trans ?_)⟩
  unfold F
  rw [show 177147*(3^27*v)=1350851717672992089*v by ring]

theorem pairA (i : Inv P) (v : ℕ) : Common P (A v) v := by
  apply common i
  · rw [show 1+177147*A v=288218170+836553055340909040670605312*v by unfold A;ring]
    exact contact (x:=⟨288218170,836553055340909040670605312⟩)
      (y:=⟨2,4052555153018976267⟩) (i:=72) (j:=0) i (by decide +kernel) v
  rw [show 2+1594323*A v=2593963523+7528977498068181366035447808*v by unfold A;ring]
  exact contact (x:=⟨2593963523,7528977498068181366035447808⟩)
    (y:=⟨1,1350851717672992089⟩) (i:=72) (j:=0) i (by decide +kernel) v

theorem pairZ (i : Inv P) (v : ℕ) : Common P (Z v) v := by
  apply common i
  · rw [show 1+177147*Z v=346676680+836553055340909040670605312*v by unfold Z;ring]
    exact contact (x:=⟨346676680,836553055340909040670605312⟩)
      (y:=⟨2,4052555153018976267⟩) (i:=72) (j:=0) i (by decide +kernel) v
  rw [show 2+1594323*Z v=3120090113+7528977498068181366035447808*v by unfold Z;ring]
  exact contact (x:=⟨3120090113,7528977498068181366035447808⟩)
    (y:=⟨1,1350851717672992089⟩) (i:=72) (j:=0) i (by decide +kernel) v

theorem binary (i : Inv P) (h : Seeds P) (m : 3^27 ∣ u) : F P u ↔ F P (2*u) := by
  obtain ⟨v,rfl⟩:=m
  obtain ⟨a,b⟩:=pairA i v
  obtain ⟨c,d⟩:=pairZ i v
  exact ⟨fun p => c.mp (h.2 v (d.mpr p)),fun p => b.mp (h.1 v (a.mpr p))⟩

theorem stable (i : Inv P) (h : Seeds P) : Stable P 27 := by
  intro u m
  have a:=binary i h m
  have b:=binary i h (dvd_mul_of_dvd_right m 2)
  have c:=binary i h (dvd_mul_of_dvd_right m 3)
  rw [show 2*(2*u)=4*u by omega] at b
  rw [show 2*(3*u)=6*u by omega] at c
  exact a.trans (b.trans ((exchange i u).trans c))

theorem eighteen (i : Inv P) (h : Seeds P) (p : x%3≠0) :
    P x ↔ F P (27^9*x) := by
  have w:=identify i (stable i h) p
  exact w

theorem seven (i : Inv P) (d : Down P) (p : x%3≠0) :
    P x ↔ F P (6*(27^3*x)) := by
  have w:=Row314RelayDrop.terminal i d (show (2*x)%3≠0 by omega)
  rw [show 9^5*(2*x)=6*(27^3*x) by ring] at w
  exact (twice i x).symm.trans w

#print axioms common
#print axioms pairA
#print axioms pairZ
#print axioms binary
#print axioms stable
#print axioms eighteen
#print axioms seven
end CollatzConjecture.Row314RelayLow
