import Collatz.Community.Ledger.B09GuardTree
import Collatz.Community.Ledger.B09DescentClock

/-! The two shifted branches have the same test at 2N-1.
A single interval hit suffices at any later parameter with the same low bits. -/
namespace CollatzConjecture.B09ShiftCenter
open B09BottomDescent AdjacentSmoothTransport B09NestedFork
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
def j (t : ℕ) := 5867+65536*t
def h (t : ℕ) := b9 (j t)
def w (t : ℕ) := 48341+59049*j t
def A (i : ℕ) := 148534684+3^19*i
def V (i : ℕ) := 29441694388+3^22*i
def U (i : ℕ) := 16*A i
def Plus (P : ℕ → Prop) (i : ℕ) :=
  let x := 4010436468+3^22*i
  P (x+1) ↔ P (9*x-1)
def Minus (P : ℕ → Prop) (i : ℕ) :=
  let x := 88325083164+3^23*i
  P (x-1) ↔ P (9*x-1)
def HitOne (P : ℕ → Prop) (N : ℕ) := P (2*N-1) ↔ P 1
def Ends (P : ℕ → Prop) (N : ℕ) :=
  (P N ↔ P 1) ∧ (P (N-1) ↔ P 1) ∧ (P (27*N-1) ↔ P 1)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private theorem carry (i a m k c p : ℕ) {x t : ℕ} (ops : List Op)
    (ok : verify a (2^m) (nf k c p) (nf m (48341+59049*a) 59049) [] (.path ops)=true)
    (app : j t=a+2^m*i) (eq : x=c+2^k*p*i)
    (paid : Paid P (h t)) : P x ↔ P (w t) := by
  unfold h at paid
  rw [app] at paid
  have r := sound inv (t:=i) (a:=a) (d:=2^m) paid (by simp [Knows]) ok
  rw [eq, w,app,show 48341+59049*(a+2^m*i)=48341+59049*a+2^m*59049*i by ring,
    scale inv k,scale inv m]
  exact r

theorem anchor {t : ℕ} (paid : Paid P (h t)) : P (w t) ↔ P 1 := by
  have a : P (5287+59049*t) ↔ P (w t) :=
    carry inv t 5867 16 0 5287 59049
      [.row 821306836 22 7,.row 1730490004 31 2,.row 923970196 19 9]
      (by decide +kernel) (by unfold j;omega) (by omega) paid
  exact a.symm.trans (interval inv paid (by omega) (by unfold h j b9;omega))

private theorem fromPath (i a m k c p : ℕ) {x t : ℕ} (ops : List Op)
    (ok : verify a (2^m) (nf k c p) (nf m (48341+59049*a) 59049) [] (.path ops)=true)
    (app : j t=a+2^m*i) (eq : x=c+2^k*p*i)
    (paid : Paid P (h t)) : P x ↔ P 1 :=
  (carry inv i a m k c p ops ok app eq paid).trans (anchor inv paid)

private theorem target (i a m k c p : ℕ) {x t : ℕ}
    (ok : nf k c p=nf m (48340+59049*a) 59049)
    (app : j t=a+2^m*i) (eq : 2*x-1=c+2^k*p*i)
    (paid : Paid P (h t)) : Q P (h t) ↔ HitOne P x := by
  have a1 := anchor inv paid
  unfold h
  rw [nine inv]
  change (P (1+(48339+59049*j t)) ↔ P (2+(48339+59049*j t))) ↔ _
  rw [show 2+(48339+59049*j t)=w t by unfold w;omega,a1,
    show 1+(48339+59049*j t)=48340+59049*a+2^m*59049*i by rw [app];ring,
    scale inv m,HitOne,eq,scale inv k,ok]

theorem plusCore (i : ℕ) (paid : Paid P (h (4+32*i))) :
    (Plus P i ↔ HitOne P (U i)) ∧ (Q P (h (4+32*i)) ↔ HitOne P (U i)) := by
  have e : P (4010436468+3^22*i+1) ↔ P 1 :=
    fromPath inv i (j 4) 21 0 4010436469 31381059609 [.row 42202213012 24 9]
      (by decide +kernel) (by unfold j;omega) (by omega) paid
  constructor
  · unfold Plus HitOne
    dsimp only
    rw [e,show 2*U i=2^5*A i by unfold U;omega,
      shortcutLabel_two_pow_mul_sub_one inv,show 9*(4010436468+3^22*i)=3^5*A i by unfold A;omega]
    exact iff_comm
  · exact target inv i (j 4) 21 5 4753109887 1162261467
      (by decide +kernel) (by unfold j;omega) (by unfold U A;omega) paid

theorem minusCore (i : ℕ) (paid : Paid P (h (120+128*i))) :
    (Minus P i ↔ HitOne P (V i)) ∧ (Q P (h (120+128*i)) ↔ HitOne P (V i)) := by
  have e : P (9*(88325083164+3^23*i)-1) ↔ P 1 :=
    fromPath inv i (j 120) 23 0 794925748475 847288609443 [.row 1239271254676 26 9]
      (by decide +kernel) (by unfold j;omega) (by omega) paid
  constructor
  · unfold Minus HitOne
    dsimp only
    rw [e,show 2*V i=2^1*V i by omega,shortcutLabel_two_pow_mul_sub_one inv,
      show 88325083164+3^23*i=3^1*V i by unfold V;omega]
  · exact target inv i (j 120) 23 1 58883388775 31381059609
      (by decide +kernel) (by unfold j;omega) (by unfold V;omega) paid

theorem plusEnds (i : ℕ) (paid : Paid P (h (4+32*i))) : Ends P (U i) := by
  refine ⟨?_,?_,?_⟩
  · exact fromPath inv i (j 4) 21 4 2376554944 1162261467
      [.row 79039901332 36 2,.row 42202213012 24 9] (by decide +kernel)
      (by unfold j;omega) (by unfold U A;omega) paid
  · exact fromPath inv i (j 4) 21 4 2376554943 1162261467
      [.row 37513078219 27 7,.row 42202213012 24 9] (by decide +kernel)
      (by unfold j;omega) (by unfold U A;omega) paid
  · exact fromPath inv i (j 4) 21 4 64166983487 31381059609
      [.row 56269617355 26 8,.row 37513078219 27 7,.row 42202213012 24 9] (by decide +kernel)
      (by unfold j;omega) (by unfold U A;omega) paid

theorem minusEnds (i : ℕ) (paid : Paid P (h (120+128*(2*i)))) : Ends P (V (2*i)) := by
  refine ⟨?_,?_,?_⟩
  · exact fromPath inv i (j 120) 24 1 29441694388 31381059609
      [.row 1101574448587 30 7,.row 1239271254676 27 9] (by decide +kernel)
      (by unfold j;omega) (by unfold V;omega) paid
  · exact fromPath inv i (j 120) 24 1 29441694387 31381059609
      [.row 1958354575282 34 5,.row 1652361672916 29 8,.row 1239271254676 27 9] (by decide +kernel)
      (by unfold j;omega) (by unfold V;omega) paid
  · exact fromPath inv i (j 120) 24 1 794925748475 847288609443
      [.row 1239271254676 27 9] (by decide +kernel)
      (by unfold j;omega) (by unfold V;omega) paid

end CollatzConjecture.B09ShiftCenter
