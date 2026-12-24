import Collatz.Community.Ledger.B09GuardTree

/-! One comparison on each of the remaining B09 branches.
On the 8 branch the other comparison is already true under Paid. -/
namespace CollatzConjecture.B09SingleDrop
open AdjacentSmoothTransport B09BottomDescent
open B09GuardTree (J)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def U (t : ℕ) := 5287+59049*t
def W (t : ℕ) := 65536*U t-8
def H (t : ℕ) := b9 (J t)
def D (t : ℕ) := (177147*U t-5)/4
def B (t : ℕ) := (8*W t-4)/3
def R (t : ℕ) := (128*W t+617)/27
def S (t : ℕ) := (64*W t-407)/27
def F (t : ℕ) := 3*W t/2-2
def X4 (t : ℕ) := (59049*U t-7)/2
def X8 (t : ℕ) := 294912*U t-8
def X120 (t : ℕ) := 82944*U t-8
def Z (t : ℕ) := 248832*U t-8

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem link (i k l c a d b : ℕ) {x y : ℕ}
    (hx : x=c+2^k*a*i) (hy : y=d+2^l*b*i)
    (eq : B09NestedFork.nf k c a=B09NestedFork.nf l d b) : P x ↔ P y := by
  rw [hx,hy,B09NestedFork.scale inv k,B09NestedFork.scale inv l,eq]

theorem target (t : ℕ) : Q P (H t) ↔ (P (W t-1) ↔ P (W t)) := by
  rw [H,nine inv]
  change (P (1+(48339+59049*J t)) ↔ P (2+(48339+59049*J t))) ↔ (P (W t-1) ↔ P (W t))
  unfold J W U
  rw [show 1+(48339+59049*(5867+65536*t))=65536*(5287+59049*t)-8-1 by omega,
      show 2+(48339+59049*(5867+65536*t))=65536*(5287+59049*t)-8 by omega]

theorem common {t : ℕ} (paid : Paid P (H t)) (ht : t%4=0) :
    P (W t) ↔ P (D t+1) := by
  have pb := paid (B t) (by unfold B W U;omega) (by unfold Bottom B W U;omega)
    (by unfold B W U H b9 J;omega)
  have hw : P (W t) ↔ P (B t) :=
    link inv (t/4) 0 3 346488824 15479341056 923970196 5159780352
      (by unfold W U;omega) (by unfold B W U;omega) (by decide +kernel)
  have hv : P (9*B t-1) ↔ P (D t+1) :=
    link inv (t/4) 21 0 8315731763 177147 234144047 10460353203
      (by unfold B W U;omega) (by unfold D U;omega) (by decide +kernel)
  exact hw.trans (pb.trans hv)

theorem sevenA (n : ℕ) : P (66+128*n) ↔ P (27*(66+128*n)+94) :=
  link inv n 7 7 66 1 1876 27 (by omega) (by omega) (by decide +kernel)

theorem sevenB (n : ℕ) : P (50+128*n) ↔ P (3*(50+128*n)-2) :=
  link inv n 7 7 50 1 148 3 (by omega) (by omega) (by decide +kernel)

theorem branch4 {t : ℕ} (paid : Paid P (H t)) (ht : t%32=4) :
    (Q P (H t) ↔ Q P (X4 t)) := by
  have hw := common inv paid (by omega)
  have pr := paid (S t) (by unfold S W U;omega) (by unfold Bottom S W U;omega)
    (by unfold S W U H b9 J;omega)
  have pf := paid (F t) (by unfold F W U;omega) (by unfold Bottom F W U;omega)
    (by unfold F W U H b9 J;omega)
  have a : P (S t) ↔ P (X4 t) :=
    link inv (t/32) 23 0 37513078219 34992 7129664830 55788550416
      (by unfold S W U;omega) (by unfold X4 U;omega) (by decide +kernel)
  have b : P (9*S t-1) ↔ P (D t+1) :=
    link inv (t/32) 24 0 337617703970 157464 10694497250 83682825624
      (by unfold S W U;omega) (by unfold D U;omega) (by decide +kernel)
  have c : P (W t-1) ↔ P (F t) :=
    link inv (t/32) 5 4 15825829879 3869835264 23738744818 11609505792
      (by unfold W U;omega) (by unfold F W U;omega) (by decide +kernel)
  have d : P (9*F t-1) ↔ P (9*X4 t-1) :=
    link inv (t/32) 19 3 213648703361 3188646 64166983469 62762119218
      (by unfold F W U;omega) (by unfold X4 U;omega) (by decide +kernel)
  rw [target inv]
  exact (iff_congr (c.trans (pf.trans d)) (hw.trans (b.symm.trans (pr.symm.trans a)))).trans iff_comm

theorem branch8 {t : ℕ} (paid : Paid P (H t)) (ht : t%128=8) :
    (Q P (H t) ↔ Q P (X8 t)) ∧ Q P (Z t) := by
  have hw := common inv paid (by omega)
  have pr := paid (R t) (by unfold R W U;omega) (by unfold Bottom R W U;omega)
    (by unfold R W U H b9 J;omega)
  have pd := paid (D t) (by unfold D U;omega) (by unfold Bottom D U;omega)
    (by unfold D U H b9 J;omega)
  have a : P (R t) ↔ P (X8 t) :=
    link inv (t/128) 11 3 148409699275 1146617856 140873269240 278628139008
      (by unfold R W U;omega) (by unfold X8 U;omega) (by decide +kernel)
  have b : P (9*R t-1) ↔ P (D t) :=
    link inv (t/128) 25 0 1335687293474 629856 21154850452 334731302496
      (by unfold R W U;omega) (by unfold D U;omega) (by decide +kernel)
  have c : P (D t) ↔ P (D t+1) :=
    link inv (t/128) 3 3 21154850452 41841412812 21154850453 41841412812
      (by unfold D U;omega) (by unfold D U;omega) (by decide +kernel)
  have e : P (W t) ↔ P (Z t) :=
    link inv (t/128) 18 12 31305170936 1889568 118861820920 459165024
      (by unfold W U;omega) (by unfold Z U;omega) (by decide +kernel)
  have g : P (9*D t-1) ↔ P (9*Z t-1) :=
    link inv (t/128) 0 12 190393654067 3012581722464 1069756388279 4132485216
      (by unfold D U;omega) (by unfold Z U;omega) (by decide +kernel)
  have ee : P (W t-1) ↔ P (59049*U t-5) :=
    link inv (t/128) 16 0 31305170935 7558272 28206467266 446308403328
      (by unfold W U;omega) (by unfold U;omega) (by decide +kernel)
  have ff : P (9*X8 t-1) ↔ P (27*(59049*U t-5)+94) :=
    link inv (t/128) 15 0 1267859423159 612220032 761574616276 12050326889856
      (by unfold X8 U;omega) (by unfold U;omega) (by decide +kernel)
  have q := sevenA inv ((59049*U t-5)/128)
  rw [show 66+128*((59049*U t-5)/128)=59049*U t-5 by unfold U;omega] at q
  have l := ee.trans (q.trans ff.symm)
  have m := hw.trans c.symm
  refine ⟨?_,e.symm.trans (m.trans (pd.trans g))⟩
  rw [target inv]
  exact (iff_congr l (m.trans (b.symm.trans (pr.symm.trans a)))).trans iff_comm

theorem branch120 {t : ℕ} (paid : Paid P (H t)) (ht : t%128=120) :
    (Q P (H t) ↔ Q P (X120 t)) := by
  have hw := common inv paid (by omega)
  have a : P (X120 t) ↔ P (D t+1) :=
    link inv (t/128) 12 0 588169755640 153055008 314044740137 334731302496
      (by unfold X120 U;omega) (by unfold D U;omega) (by decide +kernel)
  have ee : P (W t-1) ↔ P (59049*U t-5) :=
    link inv (t/128) 16 0 464726720503 7558272 418726320178 446308403328
      (by unfold W U;omega) (by unfold U;omega) (by decide +kernel)
  have ff : P (9*X120 t-1) ↔ P (3*(59049*U t-5)-2) :=
    link inv (t/128) 10 0 5293527800759 5509980288 1256178960532 1338925209984
      (by unfold X120 U;omega) (by unfold U;omega) (by decide +kernel)
  have q := sevenB inv ((59049*U t-5)/128)
  rw [show 50+128*((59049*U t-5)/128)=59049*U t-5 by unfold U;omega] at q
  have l := ee.trans (q.trans ff.symm)
  rw [target inv]
  exact (iff_congr l (hw.trans a.symm)).trans iff_comm

theorem transfer {t : ℕ} (paid : Paid P (H t))
    (ht : t%32=4 ∨ t%128=8 ∨ t%128=120) :
    ∃ x, 0<x ∧ ((x%144=46 ∧ 11*x<H t) ∨ (x%576=568 ∧ 11*x<10*H t)) ∧
      (Q P (H t) ↔ Q P x) := by
  rcases ht with h|h|h
  · refine ⟨X4 t,?_,Or.inl ?_,branch4 inv paid h⟩ <;> unfold X4 U <;> try unfold H b9 J
    all_goals omega
  · refine ⟨X8 t,?_,Or.inr ?_,(branch8 inv paid h).1⟩ <;> unfold X8 U <;> try unfold H b9 J
    all_goals omega
  · refine ⟨X120 t,?_,Or.inr ?_,branch120 inv paid h⟩ <;> unfold X120 U <;> try unfold H b9 J
    all_goals omega

end CollatzConjecture.B09SingleDrop
