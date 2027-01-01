import Collatz.Community.Ledger.B09TritTransport

/-! Removes the small comparison in the common-row reduction. -/
namespace CollatzConjecture.B09PaidSide
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 10000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem lower {t H : ℕ} (p : Paid P H) (h : 720*(1474+6561*t)≤H) :
    P (243*(1474+6561*t)+1) ↔ P (27*(1474+6561*t)+1) := by
  have g := B09TritTransport.switch inv p t 1060084 19 2 39799 11 358183 13
    (by unfold Bottom;decide) (by norm_num;omega)
    (by decide +kernel) (by decide +kernel)
  norm_num at g
  rw [show 243*(1474+6561*t)+1=358183+1594323*t by omega,
      show 27*(1474+6561*t)+1=39799+177147*t by omega]
  exact g.symm


theorem right {z H : ℕ} (p : Paid P H) (r : z%6561=1474) (fee : 2048*(27*z+1)<H) :
    P (243*z+1) ↔ P 1 := by
  have e : 1474+6561*(z/6561)=z := by clear * - r;omega
  have l := lower inv p (t:=z/6561) (by rw [e];clear * - fee;omega)
  rw [e] at l
  exact l.trans (interval inv p (by omega) fee)

theorem side {z H h : ℕ} (p : Paid P H) (r : z%6561=1474) (fee : 82944*z<H)
    (e : 2*h=81*z) : P h ↔ P (9*h+2) := by
  have v : 0<z := by clear * - r;omega
  have l : 2048*(27*z+1)<H := by clear * - fee v;omega
  have g := right inv p r l
  clear r
  have u : 6*h+1=243*z+1 := by clear * - e;omega
  have b := odd_label inv (x:=6*h+1) (y:=9*h+2) (by clear * - h;omega) (by clear * - h;omega)
  rw [←b,u,g]
  exact interval inv p (by clear * - v e;omega) (by clear * - e fee;omega)

theorem pivot {z H i : ℕ} (p : Paid P H) (e : z=95182884443292983512+3^42*i)
    (fee : 2048*(27*z+1)<H) :
    P (170942933488755846308143+2^33*3^28*i) ↔ P 1 := by
  have g := B09TritTransport.image inv 170942933488755846308143 33 28 i
  rw [show shortcutStep^[33] 170942933488755846308143=23129440919720194993417 by decide +kernel,
      show shortcutOddCount 33 170942933488755846308143+28=47 by decide +kernel] at g
  have a := right inv p (by clear * - e;rw [e];norm_num;omega : z%6561=1474) fee
  rw [show 23129440919720194993417+3^47*i=243*z+1 by clear * - e;rw [e];norm_num;omega] at g
  exact g.trans a

#print axioms lower
#print axioms right
#print axioms side
#print axioms pivot
end CollatzConjecture.B09PaidSide
