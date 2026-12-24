import Collatz.Community.Ledger.B09LeastQ

namespace CollatzConjecture.B09MarkShift
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09QuarterStep B09LeastQ B09FixedHop

def Mark (P : ℕ → Prop) (a : ℕ) : Prop :=
  0<a ∧ ¬ (P (4*a-1) ↔ P 1)

def Hit (P : ℕ → Prop) (a : ℕ) : Prop :=
  Mark P a ∧ (P a ↔ P 1)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem bad {a : ℕ} (m : Mark P a) : ¬ (P (9*a-1) ↔ P 1) := by
  have := m.1
  exact fun g => m.2 ((quarter inv (by omega) (by omega)).trans g)

theorem failed {a : ℕ} (m : Hit P a) : ¬ Q P a :=
  fun q => bad inv m.1 (q.symm.trans m.2)

theorem start {c : ℕ} (f : First P c) : Hit P c := by
  have p := f.1.1
  have b := f.1.2.2.2.1
  have w := f.2.2.2.1 c p (by omega)
  exact ⟨⟨p,fun q => f.2.1 (w.trans (q.symm.trans (quarter inv (by omega) (by omega))))⟩,w⟩

/-- A bad odd input below twice the first disagreement cannot take the short fork. -/
theorem raise {c y : ℕ} (f : First P c) (m : ¬(P y ↔ P 1))
    (o : y%2=1) (l : y<2*(4*c-1)) : ¬ (P (2*y+1) ↔ P 1) := by
  have b : 1<y := by
    have : y≠1 := by intro e;subst y;exact m Iff.rfl
    omega
  have z := fork inv o
  cases u : flag (y+1) with
  | false => exact False.elim (m ((z.2 u).trans (f.2.2.2.1 _ (by omega) (by omega))))
  | true => exact fun a => m ((z.1 u).trans a)

theorem double {c a : ℕ} (f : First P c) (m : Mark P a) (l : a<2*c) :
    Mark P (2*a) := by
  have := m.1
  have h := raise inv f m.2 (by omega) (by omega)
  rw [show 2*(4*a-1)+1=4*(2*a)-1 by omega] at h
  exact ⟨by omega,h⟩

theorem shift {a b : ℕ} (m : Mark P a) (e : 2*b=3*a) : Mark P b := by
  have := m.1
  have t := odd_label inv (x:=4*a-1) (y:=4*b-1) (by omega) (by omega)
  exact ⟨by omega,fun g => m.2 (t.trans g)⟩

theorem triple {c a : ℕ} (f : First P c) (m : Mark P a) (l : a<2*c) :
    Mark P (3*a) := shift inv (double inv f m l) (by omega)

/-- Divide out all forced factors of two, with no size test on the representative. -/
theorem divide {a b k : ℕ} (m : Mark P a) (e : 2^k*(4*b-1)=9*a-1) :
    Mark P b := by
  have p := m.1
  have g := shortcutLabel_two_pow_mul inv k (4*b-1)
  rw [e] at g
  have bp : 0<b := by
    by_contra! no
    rw [show 4*b-1=0 by omega,mul_zero] at e
    omega
  exact ⟨bp,fun h => bad inv m (g.trans h)⟩

theorem branch {c a b : ℕ} (f : First P c) (m : Mark P a)
    (e : 4*b=9*a+1) (l : b<4*c-1) : Hit P b := by
  have p := m.1
  have x : 9*a-1=2*(2*b-1) := by omega
  have t : ¬(P (2*b-1) ↔ P 1) := by
    intro h
    apply bad inv m
    rw [x,double_label inv];exact h
  have z := raise inv f t (by omega) (by omega)
  rw [show 2*(2*b-1)+1=4*b-1 by omega] at z
  exact ⟨⟨by omega,z⟩,f.2.2.2.1 _ (by omega) l⟩

theorem size {c : ℕ} (f : First P c) : 3<c := by
  have p := f.1.1
  have e := f.1.2.2.2.1
  by_contra! small
  have h := (start inv f).1.2
  rw [show 4*c-1=7 by omega] at h
  have z : P 7 ↔ P 5 := by
    have n := odd_label inv (x:=7) (y:=11) (by decide) (by decide)
    have a : P 11 ↔ P 13 := B09AfterHop.center inv 1
    have b : P 13 ↔ P 10 := B09AfterHop.down inv (by decide : 13%4=1)
    exact n.trans (a.trans (b.trans (double_label inv 5)))
  exact h (z.trans (f.2.2.2.1 5 (by omega) (by omega)))

#print axioms bad
#print axioms failed
#print axioms start
#print axioms raise
#print axioms double
#print axioms shift
#print axioms triple
#print axioms divide
#print axioms branch
#print axioms size
end CollatzConjecture.B09MarkShift
