import Collatz.Community.Ledger.B09ShiftCenter
import Collatz.Community.Ledger.B09FourLabels
/-! Two clocks for the Paid-only obstruction. The first follows -1.
The second follows the three phases -5,-7,-10 in parallel. -/
namespace CollatzConjecture.B09TwoClocks
open AdjacentSmoothTransport B09BottomDescent B09NestedFork B09ShiftCenter
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000

structure Frame (P : ℕ → Prop) (p R : ℕ) : Prop where
  pos : 10<p
  r : R%4=1
  first : P (R*p-1) ↔ P 1
  transfer : P (3*(R*p)-1) ↔ P (3*p-7)
  five : P (p-5) ↔ P 1
  upper : P (3*p-5) ↔ P 1
  seven : P (p-7) ↔ P 1
  ten : P (3*p-10) ↔ P 1

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem transfer (s a m c p : ℕ) (row : List Op) {n t : ℕ}
    (paid : Paid P (h t)) (eq : j t=a+2^m*s) (en : n=c+p*s)
    (ok : verify a (2^m) (c,p) (nf m (48340+59049*a) 59049) [] (.path row)=true) :
    P n ↔ P (w t-1) := by
  unfold h at paid
  rw [eq] at paid
  have v := sound inv (x:=(c,p)) (t:=s) paid (by simp [Knows]) ok
  rw [en,w,eq,show 48341+59049*(a+2^m*s)-1=48340+59049*a+2^m*59049*s by
      rw [mul_add]; ring_nf;omega,scale inv m]
  exact v

private theorem known (s a m c p : ℕ) (row : List Op) {n t : ℕ}
    (paid : Paid P (h t)) (eq : j t=a+2^m*s) (en : n=c+p*s)
    (ok : verify a (2^m) (c,p) (nf m (48341+59049*a) 59049) [] (.path row)=true) :
    P n ↔ P 1 := by
  apply Iff.trans _ (anchor inv paid)
  unfold h at paid
  rw [eq] at paid
  have v := sound inv (x:=(c,p)) (t:=s) paid (by simp [Knows]) ok
  rw [en,w,eq,show 48341+59049*(a+2^m*s)=48341+59049*a+2^m*59049*s by ring,scale inv m]
  exact v

private theorem compare {t : ℕ} (paid : Paid P (h t)) : Q P (h t) ↔ (P (w t-1) ↔ P 1) := by
  rw [←anchor inv paid,h,nine inv]
  change (P (1+(48339+59049*j t)) ↔ P (2+(48339+59049*j t))) ↔ _
  unfold w
  rw [show 1+(48339+59049*j t)=48341+59049*j t-1 by omega,
      show 2+(48339+59049*j t)=48341+59049*j t by omega]

def leftP (s : ℕ) := 3^11*(933059759+1162261467*s)
theorem setupPlus (s : ℕ) (paid : Paid P (h (4+32*(1644+2048*s)))) :
    Frame P (leftP s) 81 ∧
    (Plus P (1644+2048*s) ↔ (P (3*leftP s-7) ↔ P 1)) := by
  have eq : j (4+32*(1644+2048*s))=3447985899+2^32*s := by unfold j;omega
  have a : P (3*(81*leftP s)-1) ↔ P (w (4+32*(1644+2048*s))-1) :=
    transfer inv s 3447985899 32 40165163122000238 50031545098999707 []
      paid eq (by unfold leftP;omega) (by decide +kernel)
  have b : P (3*leftP s-7) ↔ P (w (4+32*(1644+2048*s))-1) :=
    transfer inv s 3447985899 32 495866211382712 617673396283947 [.row 305400179097586 31 11]
      paid eq (by unfold leftP;omega) (by decide +kernel)
  have c : P (81*leftP s-1) ↔ P 1 :=
    known inv s 3447985899 32 13388387707333412 16677181699666569 [.row 482607690425803 38 7,.row 542933651729044 35 9]
      paid eq (by unfold leftP;omega) (by decide +kernel)
  have f : P (leftP s-5) ↔ P 1 :=
    known inv s 3447985899 32 165288737127568 205891132094649 [.row 687150402969556 29 13,.row 542933651729044 35 9]
      paid eq (by unfold leftP;omega) (by decide +kernel)
  have u : P (3*leftP s-5) ↔ P 1 :=
    known inv s 3447985899 32 495866211382714 617673396283947 [.row 733788052389874 18 20,.row 193261050835156 24 15,.row 214492306855924 40 5]
      paid eq (by unfold leftP;omega) (by decide +kernel)
  have v : P (leftP s-7) ↔ P 1 :=
    known inv s 3447985899 32 165288737127566 205891132094649 [.row 361955767819348 36 8,.row 723911535638740 37 8,.row 542933651729044 35 9]
      paid eq (by unfold leftP;omega) (by decide +kernel)
  have r : P (3*leftP s-10) ↔ P 1 :=
    known inv s 3447985899 32 495866211382709 617673396283947 [.row 47664957079090 41 3,.row 214492306855924 40 5]
      paid eq (by unfold leftP;omega) (by decide +kernel)
  refine ⟨⟨by unfold leftP;omega,by decide,c,a.trans b.symm,f,u,v,r⟩,?_⟩
  obtain ⟨l,hq⟩ := plusCore inv (1644+2048*s) paid
  rw [l,←hq,compare inv paid,b]

def rightP (s : ℕ) := 3^3*(2842498428303+22876792454961*s)
theorem setupMinus (s : ℕ) (paid : Paid P (h (120+128*(508+4096*s)))) :
    Frame P (rightP s) 9 ∧
    (Minus P (508+4096*s) ↔ (P (3*rightP s-7) ↔ P 1)) := by
  have eq : j (120+128*(508+4096*s))=4269283051+2^35*s := by unfold j;omega
  have a : P (3*(9*rightP s)-1) ↔ P (w (120+128*(508+4096*s))-1) :=
    transfer inv s 4269283051 35 2072181354232886 16677181699666569 []
      paid eq (by unfold rightP;omega) (by decide +kernel)
  have b : P (3*rightP s-7) ↔ P (w (120+128*(508+4096*s))-1) :=
    transfer inv s 4269283051 35 230242372692536 1853020188851841 [.row 681430185632404 19 21]
      paid eq (by unfold rightP;omega) (by decide +kernel)
  have c : P (9*rightP s-1) ↔ P 1 :=
    known inv s 4269283051 35 690727118077628 5559060566555523 []
      paid eq (by unfold rightP;omega) (by decide +kernel)
  have f : P (rightP s-5) ↔ P 1 :=
    known inv s 4269283051 35 76747457564176 617673396283947 [.row 336129193235764 37 9,.row 672258386471572 38 9]
      paid eq (by unfold rightP;omega) (by decide +kernel)
  have u : P (3*rightP s-5) ↔ P 1 :=
    known inv s 4269283051 35 230242372692538 1853020188851841 [.row 1008387579707380 37 10]
      paid eq (by unfold rightP;omega) (by decide +kernel)
  have v : P (rightP s-7) ↔ P 1 :=
    known inv s 4269283051 35 76747457564174 617673396283947 [.row 99593835032818 40 6,.row 1062334240350139 45 5]
      paid eq (by unfold rightP;omega) (by decide +kernel)
  have r : P (3*rightP s-10) ↔ P 1 :=
    known inv s 4269283051 35 230242372692533 1853020188851841 [.row 95826119854555 13 23,.row 1134436027170772 34 12,.row 672258386471572 38 9]
      paid eq (by unfold rightP;omega) (by decide +kernel)
  refine ⟨⟨by unfold rightP;omega,by decide,c,a.trans b.symm,f,u,v,r⟩,?_⟩
  obtain ⟨l,hq⟩ := minusCore inv (508+4096*s) paid
  rw [l,←hq,compare inv paid,b]

end CollatzConjecture.B09TwoClocks
