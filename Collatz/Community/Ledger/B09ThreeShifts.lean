import Collatz.Community.Ledger.B09GuardTree

/-! After one earlier comparison the same two labels suffice.
The three reduced tests compare x+1, x and x-1 respectively with 9x-1. -/
namespace CollatzConjecture.B09ThreeShifts
open AdjacentSmoothTransport B09BottomDescent
open B09GuardTree (J)
set_option autoImplicit false
set_option maxHeartbeats 2500000

def U (t : ℕ) := 5287+59049*t
def W (t : ℕ) := 65536*U t-8
def H (t : ℕ) := b9 (J t)
def D (t : ℕ) := (177147*U t-5)/4
def B (t : ℕ) := (8*W t-4)/3

def Gap (P : ℕ → Prop) (d : ℕ) := P (d-2) ↔ P (d+1)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem target (t : ℕ) : Q P (H t) ↔ (P (W t-1) ↔ P (W t)) := by
  rw [H,nine inv]
  change (P (1+(48339+59049*J t)) ↔ P (2+(48339+59049*J t))) ↔ (P (W t-1) ↔ P (W t))
  unfold J W U
  rw [show 1+(48339+59049*(5867+65536*t))=65536*(5287+59049*t)-8-1 by omega,
      show 2+(48339+59049*(5867+65536*t))=65536*(5287+59049*t)-8 by omega]

theorem unconditional {t : ℕ} (ht : t%4=0) :
    Q P (H t) ↔ (Q P (B t) ↔ Gap P (D t)) := by
  have h := B09NestedFork.scale inv 18 346488823 59049 (t/4)
  have e : B09NestedFork.nf 18 346488823 59049 = (234144044,10460353203) := by decide +kernel
  rw [e, show 346488823+2^18*59049*(t/4)=W t-1 by unfold W U;omega,
    show value (234144044,10460353203) (t/4)=D t-2 by unfold value D U;dsimp;omega] at h
  have d := B09NestedFork.scale inv 3 923970196 5159780352 (t/4)
  have ed : B09NestedFork.nf 3 923970196 5159780352=(346488824,15479341056) := by decide +kernel
  rw [ed,show 923970196+2^3*5159780352*(t/4)=B t by unfold B W U;omega,
    show value (346488824,15479341056) (t/4)=W t by unfold value W U;dsimp;omega] at d
  have f := B09NestedFork.scale inv 21 8315731763 177147 (t/4)
  have ef : B09NestedFork.nf 21 8315731763 177147=(234144047,10460353203) := by decide +kernel
  rw [ef,show 8315731763+2^21*177147*(t/4)=9*B t-1 by unfold B W U;omega,
    show value (234144047,10460353203) (t/4)=D t+1 by unfold value D U;dsimp;omega] at f
  rw [target inv,Gap,h]
  change _ ↔ ((P (B t) ↔ P (9*B t-1)) ↔ _)
  rw [d,f]
  tauto

theorem reduce {t : ℕ} (paid : Paid P (H t)) (ht : t%4=0) :
    Q P (H t) ↔ Gap P (D t) := by
  have pb := paid (B t) (by unfold B W U;omega) (by unfold Bottom B W U;omega)
    (by unfold B W U H b9 J;omega)
  rw [unconditional inv ht]
  exact ⟨fun h => h.mp pb,fun g => iff_of_true pb g⟩

private theorem step (i k c a b : ℕ) {x y : ℕ}
    (hx : x=c+2^k*i) (hy : y=a+b*i)
    (eq : B09NestedFork.nf k c 1=(a,b)) : P x ↔ P y := by
  have p := B09NestedFork.scale inv k c 1 i
  rw [mul_one,eq,←hx] at p
  rw [hy]
  exact p

theorem plus (n : ℕ) : Gap P (9+8*n) ↔ (P (3*n+3+1) ↔ P (9*(3*n+3)-1)) := by
  unfold Gap
  refine (iff_congr (step inv n 3 7 26 27 ?_ ?_ (by decide +kernel))
    (step inv n 3 10 4 3 ?_ ?_ (by decide +kernel))).trans iff_comm <;> omega

theorem zeroShift (n : ℕ) : Gap P (20+32*n) ↔ Q P (3*n+2) := by
  unfold Gap
  change _ ↔ (P (3*n+2) ↔ P (9*(3*n+2)-1))
  refine (iff_congr (step inv n 5 18 17 27 ?_ ?_ (by decide +kernel))
    (step inv n 5 21 2 3 ?_ ?_ (by decide +kernel))).trans iff_comm <;> omega

theorem minus (n : ℕ) : Gap P (8+32*n) ↔ (P (9*n+3-1) ↔ P (9*(9*n+3)-1)) := by
  unfold Gap
  refine iff_congr (step inv n 5 6 2 9 ?_ ?_ (by decide +kernel))
    (step inv n 5 9 26 81 ?_ ?_ (by decide +kernel)) <;> omega

theorem four (i : ℕ) (paid : Paid P (H (4+32*i))) :
    let x := 4010436468+3^22*i
    19*x<H (4+32*i) ∧ (Q P (H (4+32*i)) ↔ (P (x+1) ↔ P (9*x-1))) := by
  dsimp only
  constructor
  · unfold H b9 J;omega
  rw [reduce inv paid (by omega),
    show D (4+32*i)=9+8*(1336812155+3^21*i) by unfold D U;omega,
    plus inv,show 3*(1336812155+3^21*i)+3=4010436468+3^22*i by omega]

theorem eight (i : ℕ) (paid : Paid P (H (8+128*i))) :
    let x := 1983267230+3^22*i
    78*x<H (8+128*i) ∧ (Q P (H (8+128*i)) ↔ Q P x) := by
  dsimp only
  constructor
  · unfold H b9 J;omega
  rw [reduce inv paid (by omega),
    show D (8+128*i)=20+32*(661089076+3^21*i) by unfold D U;omega,
    zeroShift inv,show 3*(661089076+3^21*i)+2=1983267230+3^22*i by omega]

theorem oneTwenty (i : ℕ) (paid : Paid P (H (120+128*i))) :
    let x := 88325083164+3^23*i
    26*x<H (120+128*i) ∧ (Q P (H (120+128*i)) ↔ (P (x-1) ↔ P (9*x-1))) := by
  dsimp only
  constructor
  · unfold H b9 J;omega
  rw [reduce inv paid (by omega),
    show D (120+128*i)=8+32*(9813898129+3^21*i) by unfold D U;omega,
    minus inv,show 9*(9813898129+3^21*i)+3=88325083164+3^23*i by omega]

end CollatzConjecture.B09ThreeShifts
