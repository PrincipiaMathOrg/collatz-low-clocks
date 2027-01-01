import Collatz.Community.Ledger.B09Grammar

/-! Earlier-row exits on the B progression. Three inverse words act
for arbitrary odd-run lengths. The last identity uses a larger address
than the original input, followed by a steeper descent on the left arm. -/
namespace CollatzConjecture.B09BExits
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

theorem lift {H t : ℕ} (paid : Paid P H) (budget : 946+4608*t<H) :
    P (235+1152*t) ↔ P (100+486*t) := by
  have p := paid (946+4608*t) (by positivity) (by unfold Bottom;omega) budget
  rw [show 9*(946+4608*t)-1=8513+2^9*81*t by omega,
      show 946+4608*t=946+2^8*18*t by ring,
      nf inv 9 8513 81 449 2187 t (by decide +kernel),
      nf inv 8 946 18 100 486 t (by decide +kernel)] at p
  exact (nf inv 7 235 9 449 2187 t (by decide +kernel)).trans p.symm

theorem trit1 {H t : ℕ} (paid : Paid P H) (budget : 91+288*t<H) :
    P (307+972*t) ↔ P (91+288*t) := by
  have p := paid (91+288*t) (by positivity) (by unfold Bottom;omega) budget
  rw [show 9*(91+288*t)-1=818+2^3*324*t by omega,
      nf inv 3 818 324 307 972 t (by decide +kernel)] at p
  exact p.symm

theorem trit2 {H t : ℕ} (paid : Paid P H) (budget : 82+576*t<H) :
    P (415+2916*t) ↔ P (82+576*t) := by
  have p := paid (82+576*t) (by positivity) (by unfold Bottom;omega) budget
  rw [show 9*(82+576*t)-1=737+2^4*324*t by omega,
      nf inv 4 737 324 415 2916 t (by decide +kernel)] at p
  exact p.symm

theorem trit3 {H t : ℕ} (paid : Paid P H) (budget : 235+1152*t<H) :
    P (595+2916*t) ↔ P (235+1152*t) := by
  have p := paid (235+1152*t) (by positivity) (by unfold Bottom;omega) budget
  rw [show 9*(235+1152*t)-1=2114+2^5*324*t by omega,
      nf inv 5 2114 324 595 2916 t (by decide +kernel)] at p
  exact p.symm

theorem exit {H x : ℕ} (paid : Paid P H) (hx : 118≤x) (budget : 36*x<H)
    (res : x%128=27 ∨ x%108=35 ∨ x%324=47 ∨ x%324=67) :
    ∃ n, 0<n ∧ 37*n+333<168*x ∧ (P (9*x-8) ↔ P n) := by
  rcases res with h|h|h|h
  · obtain ⟨t,ht⟩ : ∃ t, x=27+128*t := ⟨x/128,by omega⟩
    refine ⟨100+486*t,by omega,by omega,?_⟩
    rw [show 9*x-8=235+1152*t by omega]
    exact lift inv paid (by omega)
  · obtain ⟨t,ht⟩ : ∃ t, x=35+108*t := ⟨x/108,by omega⟩
    refine ⟨91+288*t,by omega,by omega,?_⟩
    rw [show 9*x-8=307+972*t by omega]
    exact trit1 inv paid (by omega)
  · obtain ⟨t,ht⟩ : ∃ t, x=47+324*t := ⟨x/324,by omega⟩
    refine ⟨82+576*t,by omega,by omega,?_⟩
    rw [show 9*x-8=415+2916*t by omega]
    exact trit2 inv paid (by omega)
  · obtain ⟨t,ht⟩ : ∃ t, x=67+324*t := ⟨x/324,by omega⟩
    refine ⟨235+1152*t,by omega,by omega,?_⟩
    rw [show 9*x-8=595+2916*t by omega]
    exact trit3 inv paid (by omega)

#print axioms exit
end CollatzConjecture.B09BExits
