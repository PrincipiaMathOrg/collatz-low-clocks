import Collatz.Community.Ledger.B09OddPrice

/-! Accounting for the earlier comparisons exactly. These identities
use only shortcut invariance and work even when an earlier Q fails. -/
namespace CollatzConjecture.B09RowSwitch
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

theorem join (A B C : Prop) : ((A ↔ B) ↔ (B ↔ C)) ↔ (A ↔ C) := by tauto
theorem flip (A B C : Prop) : ((A ↔ B) ↔ (C ↔ B)) ↔ (A ↔ C) := by tauto
theorem rejoin (A B C : Prop) : ((A ↔ B) ↔ C) ↔ (A ↔ (B ↔ C)) := by tauto
theorem across (A B C D : Prop) :
    (A ↔ B) ↔ (((A ↔ C) ↔ (D ↔ B)) ↔ (D ↔ C)) := by tauto

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem swap (t : ℕ) : (P (227+2187*t) ↔ P (3*(227+2187*t)-1)) ↔ Q P (955+9216*t) := by
  have l := shortcutLabel_add_mul_of_eq (k:=10) (r:=955) (y:=227) (c:=5)
    (β:=9216) (γ:=2187) (u:=9) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  have r := shortcutLabel_add_mul_of_eq (k:=10) (r:=8594) (y:=680) (c:=4)
    (β:=82944) (γ:=6561) (u:=81) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) t
  unfold Q
  rw [l,show 9*(955+9216*t)-1=8594+82944*t by omega,r,
      show 3*(227+2187*t)-1=680+6561*t by omega]

theorem lower (s : ℕ) :
    (P (523+2592*s) ↔ P (3971+19683*s)) ↔ (Q P (523+2592*s) ↔ Q P (7435+36864*s)) := by
  have f := shortcutLabel_add_mul_of_eq (k:=12) (c:=5) (u:=81)
    (r:=66914) (β:=331776) (y:=3971) (γ:=19683)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) s
  have g := shortcutLabel_add_mul_of_eq (k:=7) (c:=4) (u:=288)
    (r:=7435) (β:=36864) (y:=4706) (γ:=23328)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) s
  unfold Q
  rw [show 9*(7435+36864*s)-1=66914+331776*s by omega,f,g,
      show 9*(523+2592*s)-1=4706+23328*s by omega]
  exact (join _ _ _).symm

#print axioms join
#print axioms flip
#print axioms rejoin
#print axioms across
#print axioms swap
#print axioms lower
end CollatzConjecture.B09RowSwitch
